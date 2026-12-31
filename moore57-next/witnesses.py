"""Independent finite check of all eleven lower bounds with no imports from the Lean sources.
Usage: python3 witnesses.py [--save DIR]. Standard library, Python 3.9+.
Every row identifier is zero-based. A vertex in its own cover row is never a graph loop.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from math import comb
import json, argparse, gzip
ROWS=[(3,3081,3243),(3,3082,3244),(5,2973,3233),(5,2974,3234),
      (7,2869,3226),(7,2870,3227),(9,2769,3219),(9,2770,3220),
      (11,2673,3212),(11,2674,3213),(13,2581,3205)]
def require(ok,reason):
    if not ok:raise ValueError(reason)
def construct(m,order):
    p=59
    t=54 if m==3 else 53
    extra=order-1-60*t
    require(0<=extra<=p,'partial column')
    def pole(x):return 1+60*x
    def point(x,y):return 2+60*x+(y%p)
    # A closed row for infinity, one row for each point at infinity,
    # 59 affine points in each full column, and the partial column.
    sets=[{0}|{pole(i) for i in range(t)}]
    for i in range(t):
        sets.append({0}|{point(i,j) for j in range(t)})
        for j in range(p):
            sets.append({pole(i)}|{point(k,i*k-j) for k in range(t)})
    for j in range(extra):
        sets.append({len(sets)}|{point(k,t*k-j) for k in range(t)})
    g=[set() for _ in sets]
    for i,row in enumerate(sets):
        for j in row:
            if i!=j:
                g[i].add(j)
                g[j].add(i)
    return g,sets,t,extra
def encode(g,sets):
    return json.dumps({'adjacency':[sorted(s) for s in g],'closed_rows':[sorted(s) for s in sets]},
        separators=(',',':'),sort_keys=True).encode()
def intersections(rows,limit):
    # Each pair of labels can occur in only one row. Integer bitsets implement
    # this same test through intersections of all unordered pairs of rows.
    masks=[sum(1<<i for i in row) for row in rows]
    for i,a in enumerate(masks):
        for j in range(i):
            both=a & masks[j]
            if both & (both-1):raise ValueError(limit)
    return comb(len(rows),2)
def validate(m,n,value,g,sets,t,extra):
    N=value-1
    require(len(g)==len(sets)==N,'size')
    for i,(row,L) in enumerate(zip(g,sets)):
        require(i not in row and all(0<=j<N and i in g[j] for j in row),'simple undirected graph')
        require(len(L)==t+1 and L<=row|{i},'short or uncovered row')
    cover=m*(t+1)-comb(m,2)
    require(N-cover<n,'insufficient coverage')
    pairs=intersections(g,'four-cycle')
    require(intersections(sets,'two common row entries')==pairs,'row pairs')
    return dict(m=m,n=n,lower=value,vertices=N,edges=sum(map(len,g))//2,
        row_size=t+1,partial_size=extra,covered_at_least=cover,common_non_neighbors_at_most=N-cover,
        pairs_per_test=pairs,graph_and_rows_sha256=sha256(encode(g,sets)).hexdigest())
def run(dest=None):
    records=[]
    if dest:dest.mkdir(parents=True,exist_ok=True)
    for m,n,v in ROWS:
        g,sets,t,extra=construct(m,v-1)
        rec=validate(m,n,v,g,sets,t,extra);records.append(rec)
        if dest:
            p=dest/f'K{m}_{n}.json.gz';payload=encode(g,sets)
            p.write_bytes(gzip.compress(payload,compresslevel=6,mtime=0))
            require(gzip.decompress(p.read_bytes())==payload,'export mismatch')
    negative=[]
    for change in ('loop','remove','overstate','square'):
        g,sets,t,e=construct(13,3204);n=2581
        if change=='loop':g[0].add(0)
        if change=='remove':sets[1].pop()
        if change=='overstate':n-=1
        if change=='square':
            for x,y in [(0,1),(1,2),(2,3),(3,0)]:g[x].add(y);g[y].add(x)
        try:validate(13,n,3205,g,sets,t,e)
        except ValueError as exc:negative.append([change,str(exc)])
        else:raise RuntimeError('control passed by mistake')
    return dict(results=records,tests_per_pair=2,pair_tests=2*sum(r['pairs_per_test'] for r in records),controls=negative)
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--save',type=Path)
    print(json.dumps(run(parser.parse_args().save),indent=2))
