#!/usr/bin/env python3
"""Certified stopping condition, plus constructive recovery, for a diameter-2 Moore graph.
Input JSON: {"k": 7, "N": 50, "edges": [[0,1], ...]}. Labels 0..k*k. Undirected,
simple, no triangles or 4-cycles, maximum degree k. Standard library only.

The proof in RamseyDeficit.lean certifies the mathematical rule. This Python
implementation separately checks every proposed output by direct traversal.
"""
import argparse
import json
import sys
from pathlib import Path

class InvalidGraph(ValueError):
    pass

def bits(s):
    while s:
        t=s & -s
        yield t.bit_length()-1
        s ^= t

def read(data):
    if type(data) is not dict: raise InvalidGraph('expected JSON object')
    k=data.get('k'); n=data.get('N')
    if type(k) is not int or k<2 or type(n) is not int or n!=k*k+1:
        raise InvalidGraph('require integral k>=2 and N=k^2+1')
    edges=data.get('edges')
    if type(edges) is not list:raise InvalidGraph('edges must be an array')
    adj=[0]*n
    for edge in edges:
        if type(edge) is not list or len(edge)!=2 or any(type(t) is not int or not 0<=t<n for t in edge):
            raise InvalidGraph('two distinct labels in [0,N) required')
        i,j=edge
        if i==j or adj[i]>>j&1: raise InvalidGraph('loops and repeated undirected edges are not allowed')
        adj[i]|=1<<j; adj[j]|=1<<i
    return k,adj

def inspect(k,adj):
    # Each two-step branch must be disjoint from all other branches and the first layer.
    n=len(adj)
    short=0; deficit=0; far=[]
    for i,ns in enumerate(adj):
        d=ns.bit_count()
        if d>k: raise InvalidGraph(f'overfull vertex {i}')
        if d<k: short|=1<<i; deficit+=k-d
        seen=(1<<i)|ns
        for j in bits(ns):
            branch=adj[j] ^ (1<<i)
            if branch & seen:
                raise InvalidGraph(f'triangle or four-cycle at {i} via {j}')
            seen|=branch
        far.append(((1<<n)-1)^seen)
    return short,deficit,far

def verify(k,adj):
    """Different implementation: integer sets and the defining common-neighbour counts."""
    n=len(adj)
    if n!=k*k+1: raise InvalidGraph('incorrect order')
    sets=[set(bits(ns)) for ns in adj]
    for i,x in enumerate(sets):
        if len(x)!=k or i in x or any(j>=n or i not in sets[j] for j in x):
            raise InvalidGraph('invalid degree, loop, or asymmetry')
        seen=set()
        for j in x:
            b=sets[j]-{i}
            if x.intersection(b) or seen.intersection(b):
                raise InvalidGraph('repeated 2-path or triangle')
            seen.update(b)
        if len(seen)!=n-k-1:
            raise InvalidGraph('uncovered pair')
    return True

def solve(data):
    k,adj=read(data); n=len(adj)
    short,total,far=inspect(k,adj)
    original=[*adj]
    base={'k':k,'N':n,'input_edges':len(data['edges']),'missing_edges':total//2,
          'below_degree_sum_threshold':total<k, 'steps':[]}
    while short:
        choices={}
        for x,ns in enumerate(adj):
            for w in bits(ns & ~short):
                if adj[w]&short&~(1<<x)==0:
                    choices[x]=w
                    break
        frame=len(choices)==n
        if total<k and not frame:
            raise RuntimeError('deviation from the proved degree-deficit criterion')
        required=set()
        marks=[]
        for x in bits(short):
            w=choices.get(x)
            if w is None:continue
            ys=list(bits(far[w]))
            if len(ys)!=k-adj[x].bit_count():
                raise RuntimeError('inconsistent anchor count')
            marks.append([x,w,ys])
            for y in ys: required.add(tuple(sorted((x,y))))
        base['steps'].append({'anchors':len(choices),'all_have_anchor':frame,'recover':marks})
        if not required:
            return dict(base,status='undecided',residual_degree_deficit=total,
                        reason='no forced edge from an anchor')
        for x,y in sorted(required):
            if x==y or adj[x]>>y&1:raise RuntimeError('proposed non-new edge')
            adj[x]|=1<<y;adj[y]|=1<<x
        try:
            short,total,far=inspect(k,adj)
        except InvalidGraph as exc:
            if frame: raise RuntimeError('contradiction with anchor theorem') from exc
            # Outside the proved global guarantee the program declines to make a claim.
            return dict(base,status='undecided',reason='local proposals conflict: '+str(exc))
        if frame and short:raise RuntimeError('incomplete frame recovery')
    verify(k,adj)
    if any(before & ~after for before,after in zip(original,adj)):
        raise RuntimeError('lost edge')
    added=[[i,j] for i in range(n) for j in bits(adj[i]^original[i]) if i<j]
    if len(added)!=base['missing_edges']: raise RuntimeError('bad edit count')
    return dict(base,status='verified_completion',added=added,output_edges=n*k//2,
                one_pass_guarantee=(not base['steps'] or base['steps'][0]['all_have_anchor']))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('graph',type=Path)
    args=p.parse_args()
    try:
        r=solve(json.loads(args.graph.read_text()))
    except (InvalidGraph,OSError,json.JSONDecodeError) as e:
        print(json.dumps({'status':'invalid_input','reason':str(e)}))
        return 2
    print(json.dumps(r,sort_keys=True))
    return 0 if r['status']=='verified_completion' else 3

if __name__=='__main__':sys.exit(main())
