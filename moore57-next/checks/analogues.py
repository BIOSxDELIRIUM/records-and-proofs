"""Finite checks in three existing Moore graphs and in the k=57 arithmetic.
The small graphs test the identities and edge-witness construction. They are not
evidence of existence in degree 57. Standard library only, Python 3.9 or later.
"""
from itertools import combinations
from collections import Counter
from math import comb
import json

def require(ok, reason):
    if not ok:
        raise ArithmeticError(reason)

def small_graph(k):
    size = k*k+1
    g = [set() for _ in range(size)]
    def edge(x,y):
        g[x].add(y)
        g[y].add(x)
    if k == 2:
        for i in range(5): edge(i,(i+1)%5)
    elif k == 3:
        pairs=list(map(set,combinations(range(5),2)))
        for a,b in combinations(range(size),2):
            if pairs[a].isdisjoint(pairs[b]): edge(a,b)
    elif k == 7:
        for i in range(5):
            for x in range(5):
                p=5*i+x
                edge(p,5*i+(x+1)%5)
                edge(25+p,25+5*i+(x+2)%5)
                for j in range(5): edge(p,25+5*j+(x+i*j)%5)
    else:
        raise ValueError(k)
    for x in range(size):
        require(len(g[x])==k and x not in g[x], 'regular simple')
    for x,y in combinations(range(size),2):
        require(len(g[x]&g[y]) + int(y in g[x]) == 1, 'common-neighbour identity')
    return g

def coverage(g,S):
    return set(S).union(*(g[x] for x in S))

def checks(k):
    g=small_graph(k)
    V=set(range(len(g)))
    allrows=Counter()
    recorded={}
    for u in sorted(V):
        for v in sorted(g[u]):
            allrows['oriented_edges']+=1
            C=g[v]|{v}
            gminus=[A.copy() for A in g]
            gminus[u].remove(v)
            gminus[v].remove(u)
            for w in sorted(g[u]-{v}):
                S={u,w}
                while True:
                    s=len(S)
                    label='s%d_'%s
                    allrows[label+'packs']+=1
                    h=[len(S & A) for A in g]
                    B={x for x in V if h[x]==2}
                    r=[len(B & A) for A in g]
                    T={x for x in V if r[x]>0}
                    W=coverage(g,S)
                    require(S & C=={u},'root')
                    require(max(h)<=2 and all(h[x]==1 for x in S),'pack')
                    require(len(B)==comb(s,2)-s//2,'B count')
                    require(len(W)==s*(k+1)-s*s//2,'matching coverage')
                    require(sum(h)==s*k and sum(r)==len(B)*k,'first moment')
                    require(sum(a*a for a in r)+sum(r[x] for x in B)==len(B)*(len(B)+k-1),'second moment')
                    for x in V:
                        require(sum(h[y] for y in g[x])+h[x]==s+(k-1)*(x in S),'two walks')
                        require((r[x]==s-2 if x in S else 2*r[x]+h[x]<=s),'local r bound')
                    candidates=V-S-B-T-C
                    if not candidates: allrows[label+'no_choice']+=1
                    for z in candidates:
                        Wp=coverage(g,S|{z})
                        Wm=coverage(gminus,S|{z})
                        m=s+1
                        require(len(Wp)==m*(k+1)-m*m//2,'odd cover')
                        require(Wp-Wm=={v} and Wm<=Wp,'deleted edge failed')
                        if z not in g[u]:
                            require((S|{z}) & g[u]=={w},'mate recovery')
                            tag=(frozenset([u,v]),frozenset(S|{z}))
                            require(tag not in recorded,'duplicate left side')
                            recorded[tag]=(u,v,w)
                            allrows[label+'distinct_mate_marked']+=1
                        allrows[label+'valid_extensions']+=1
                        allrows[label+'z_degree_'+str(h[z])]+=1
                    # Deterministically follow a legal branch from each rooted pair.
                    free=V-W-T-C
                    candidate=next(((a,b) for a in sorted(free) for b in sorted(g[a] & free) if a<b),None)
                    if candidate is None: break
                    S.update(candidate)
    return dict(sorted(allrows.items()))

def arithmetic():
    rows=[]
    for s in range(2,13,2):
        b=comb(s,2)-s//2
        cover=58*s-s*s//2
        greedy=3250-cover-55*b-58
        if s<=10: require(greedy>=462,'greedy minimum')
        upper=(348*b+36*s-b*b)//6
        for inside in [True,False]:
            for r in range(11 if inside else 7):
                require(r*r+6*(r>0)<=7*r+36*inside,'polynomial remainder')
        if s==12:
            require((b,cover,upper)==(60,624,2952),'last row')
            require(3250-upper-b-58==180,'last choices')
            require(3250-s-(57*b-s*(s-2))+(comb(b,2)-5*b//2-s*comb(s-2,2))//3==298,'outside zeros')
            require(cover+58-s==670 and 3250-(670-1)==2581,'last threshold')
        else:
            require(upper<=2200,'support estimate')
        if s<12: require(3250-cover-upper-58>=549,'greedy margin')
        if s==12:
            extra=57-(s-2)-2
            require(180-extra==135 and 2*56*135==15120,'distinct small sides')
        rows.append(dict(s=s,b=b,W=cover,greedy_lower=greedy if s<12 else None,touch_bound=upper))
    require(16*57*401>401*400+72*(3250-401),'independent 401')
    require(16*57*400==400*399+72*(3250-400),'independent 400 boundary')
    return rows
if __name__=='__main__':
    print(json.dumps({'k57_arithmetic':arithmetic(),'actual_graphs':{k:checks(k) for k in (2,3,7)}},indent=2))
