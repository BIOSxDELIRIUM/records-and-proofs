from itertools import combinations, product
from collections import Counter
from math import isqrt

def graphs():
    pairs = list(combinations(range(5),2))
    yield [[j for j,y in enumerate(pairs) if set(x).isdisjoint(y)] for x in pairs]
    adj=[set() for i in range(50)]
    def edge(x,y):
        adj[x].add(y)
        adj[y].add(x)
    for a,b in product(range(5),repeat=2):
        edge(5*a+b,5*a+(b+1)%5)
        edge(25+5*a+b,25+5*a+(b+2)%5)
        for t in range(5):
            edge(5*a+b,25+5*t+(a*t+b)%5)
    yield list(map(sorted,adj))

def inverse(g):
    return bytes(g.index(i) for i in range(len(g)))

def compose(g,h):
    return bytes(g[i] for i in h)

def group(gens,n):
    identity=bytes(range(n))
    seen={identity}
    queue=[identity]
    for g in queue:
        for h in gens:
            p=compose(g,h)
            if p not in seen:
                seen.add(p)
                queue.append(p)
    return queue

def check(adj):
    k=len(adj[0])
    n=k-1
    assert len(adj)==1+k*k
    for i,a in enumerate(adj):
        assert len(set(a))==k
        for j,b in enumerate(adj):
            assert (i in b)==(j in a)
            if i!=j:
                assert len(set(a)&set(b))==int(i not in b)
    counts=Counter()
    for r in range(len(adj)):
        leaves=[sorted(set(adj[b])-{r}) for b in adj[r]]
        for t in range(1,k):
            leaves[t]=[next(iter(set(adj[x])&set(leaves[t]))) for x in leaves[0]]
        s={(i,j):bytes(next(z for z,v in enumerate(b) if v in adj[x]) for x in a)
           for i,a in enumerate(leaves) for j,b in enumerate(leaves) if i!=j}
        for i,j in s:
            assert inverse(s[i,j])==s[j,i]
            if i==0: assert s[i,j]==bytes(range(n))
            paths=[s[i,j]]+[compose(s[t,j],s[i,t]) for t in range(k) if t not in (i,j)]
            assert all(sorted(col)==list(range(n)) for col in zip(*paths))
            for d in (0,1,2):
                if n-d>0:
                    assert all(len(set(col))==n-d for col in zip(*paths[:n-d]))
        G=group(set(s.values()),n)
        counts[len(G)]+=1
        assert len({p[0] for p in G})==n
        # H^2+H on each block has off-diagonal block J, diagonal nI.
        root=isqrt(1+4*n)
        a=(root-1)//2
        assert root*root==1+4*n and k*a*(n-1)%root==0
        if r==0:
            open('graph%d.bin'%k,'wb').write(b''.join(sorted(G)))
    print('degree',k,'all roots group sizes',counts,'negative multiplicity',k*a*(n-1)//root)
def residual(A):
    # Derangements preserving each control graph by the two explicit models.
    if len(A)==10:
        v=list(combinations(range(5),2))
        g=[v.index(tuple(sorted((i+1)%5 for i in p))) for p in v]
    else:
        g=[5*((a+1)%5)+(b-a)%5 for a,b in product(range(5),repeat=2)]
        g+=[25+5*((t+1)%5)+(y+t+1)%5 for t,y in product(range(5),repeat=2)]
    assert sorted(g)==list(range(len(A)))
    assert all({g[y] for y in a}==set(A[g[i]]) and g[i]!=i for i,a in enumerate(A))
    for t in (1,2):
        rows=[{x,g[x]} if t==2 else {g[x]} for x in range(len(A))]
        for i,a in enumerate(A):
            assert Counter(y for j in a for y in rows[j])==Counter(y for j in rows[i] for y in A[j])
    cycles=[]
    for i in range(len(A)):
        if any(i in x for x in cycles):continue
        x=[i]
        while g[x[-1]]!=i:x.append(g[x[-1]])
        cycles.append(x)
    for c in cycles:
        for d in cycles:
            for i,x in enumerate(c):
                for j,y in enumerate(d):
                    assert (x in A[y])==(c[i-1] in A[d[j-1]])
        for k in range(1,len(c)+1):
            assert Counter(tuple(x in a for x in c[:k]) for a in A)==Counter(
                tuple(x in a for x in (c[1:]+c[:1])[:k]) for a in A)
    print('control residual cycles',list(map(len,cycles)))
if __name__=='__main__':
    for A in graphs():
        check(A)
        residual(A)
    open('cyclic.bin','wb').write(b''.join(bytes((x+y)%56 for x in range(56)) for y in range(56)))
