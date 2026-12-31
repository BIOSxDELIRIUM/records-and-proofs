"""Validate the two K5 certificates without enumerating 5-subsets.

For each vertex v a set L(v) of 54 covered vertices is explicitly constructed.
We check L(v) lies in the closed neighbourhood and distinct L's meet in at
most one point. Thus every five vertices cover at least 5*54-binomial(5,2).
"""
from pathlib import Path
from hashlib import sha256
from math import comb
import argparse
import gzip
import json


def simple_graph(extra):
    q = 59
    full = 53
    N = 1 + full*(q+1) + extra
    def inf(i): return 1 + i*(q+1)
    def point(i,y): return inf(i)+1+y
    raw = [{0, *(inf(i) for i in range(full))}]
    for i in range(full):
        raw.append({0, *(point(i,y) for y in range(full))})
        for y in range(q):
            raw.append({inf(i), *(point(j, (i*j-y)%q) for j in range(full))})
    for y in range(extra):
        raw.append({len(raw), *(point(j, (full*j-y)%q) for j in range(full))})
    assert len(raw) == N
    # Include the two orientations and remove every self-incidence.
    links = [set() for _ in raw]
    for a, row in enumerate(raw):
        for b in row:
            if b != a:
                links[a].add(b)
                links[b].add(a)
    return raw, links


def masks(rows): return [sum(1<<i for i in row) for row in rows]


def verify(extra, export):
    L,G = simple_graph(extra)
    N = len(G)
    for x, (row, neighbours) in enumerate(zip(L,G)):
        assert len(row) == 54 and row.issubset(neighbours | {x})
        assert x not in neighbours and all(x in G[y] for y in neighbours)
    for collection in (L,G):
        a=masks(collection)
        for i,row in enumerate(a):
            for other in a[:i]:
                c=row & other
                assert (c & (c-1))==0
    # This checks the graph and the row certificate separately.
    n=N-(5*54-comb(5,2))+1
    assert (N,n) in ((3232,2973),(3233,2974))
    body=json.dumps(dict(N=N,m=5,n=n, rows=[sorted(row) for row in L],
                         adjacent=[sorted(row) for row in G]), separators=(',',':')).encode()
    if export:
        Path(f'K5_{n}_witness.json.gz').write_bytes(gzip.compress(body,mtime=0))
    return dict(order=N,n=n,edges=sum(map(len,G))//2,certified_pairs_per_test=comb(N,2),
                row_size=54, min_five_cover=260, max_common_non_neighbours_upper_bound=n-1,
                graph_and_certificate_sha256=sha256(body).hexdigest())


def numerical():
    margins=[]
    for N in range(3249,3252):
        for n in (2973,2974):
            # Use the same uniform degree and incident pair budgets as in Lean.
            min_sum=N+1-n-5
            assert min_sum >= 271
            dmax=5*(N-1)//(min_sum-5)
            assert dmax <=61
            assert min_sum - 4*dmax >= 27
            lower_triple=min_sum-2*dmax
            nc_max=(15*(N-1)-(min_sum-5)*lower_triple)//5
            assert nc_max <= 1823
            blocked=4+(N-n-108)+nc_max+3*dmax
            assert blocked < N
            for d in range(49,64):
                L=n+108
                deficit=(d-1)*L - d*(n-1) - (d-1)*(d-2)
                assert deficit==3136-n-110-(d-56)**2
                assert deficit>0
                margins.append(deficit)
    # The two adjacent degrees outside the advertised interval are not ruled
    # out by the one displayed inequality. This prevents an inflated claim.
    assert all(3136-2974-110-(d-56)**2<=0 for d in (48,64))
    return dict(checked=len(margins),minimum_branch_contradiction=min(margins),
                guard_degrees_outside=[48,64])


if __name__=='__main__':
    if not __debug__: raise SystemExit('Run with assertions enabled')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export',action='store_true',help='write the two labelled graphs and row certificates')
    opts=parser.parse_args()
    report={'descent':numerical(),'witnesses':[verify(u,opts.export) for u in (51,52)]}
    print(json.dumps(report,indent=2))
