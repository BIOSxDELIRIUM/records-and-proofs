"""The 35 symmetric Pauli matrices of R^8 (labels in F_2^6) cannot be split into ten blocks {a,b,ab}
(commuting) and one block {c,a,b,ca,cb} (a,b anticommute, c commutes with both). Exhaustive exact cover, standard library."""
from itertools import combinations, product
P=[p for p in product((0,1),repeat=6) if any(p) and sum(p[2*i]*p[2*i+1] for i in range(3))%2==0]   # (x,z) per factor, even number of Y
mul=lambda a,b: tuple(x^y for x,y in zip(a,b))
com=lambda a,b: sum(a[2*i]*b[2*i+1]+a[2*i+1]*b[2*i] for i in range(3))%2==0
idx={p:i for i,p in enumerate(P)}
T={frozenset((idx[a],idx[b],idx[mul(a,b)])) for a,b in combinations(P,2) if com(a,b) and mul(a,b) in idx}
Q={frozenset(idx[x] for x in (c,a,b,mul(c,a),mul(c,b))) for a,b in combinations(P,2) if not com(a,b)
   for c in P if com(a,c) and com(b,c) and mul(c,a) in idx and mul(c,b) in idx}
T=[sum(1<<i for i in t) for t in T]; Q=[sum(1<<i for i in q) for q in Q if len(q)==5]
by=[[t for t in T if t>>i&1] for i in range(35)]; nodes=0
def cover(left):
    global nodes; nodes+=1
    if not left: return 1
    best=min((i for i in range(35) if left>>i&1), key=lambda i: sum(t&left==t for t in by[i]))
    return sum(cover(left^t) for t in by[best] if t&left==t)
full=(1<<35)-1
print(len(P),'matrices,',len(T),'triples,',len(Q),'fives; divisions found:',sum(cover(full^q) for q in Q),'; nodes',nodes)
