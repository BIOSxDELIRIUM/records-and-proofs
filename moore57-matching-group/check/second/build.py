"""Construct the action, its normaliser and the conjugacy data, using stdlib only."""
import sys, itertools as it
if sys.platform=='darwin':
    import ctypes
    ctypes.CDLL(None).pthread_set_qos_class_self_np(21,-10)
from collections import Counter
from tests import inverse

def mul(a,b): return 0 if not a*b else 1+(a+b-2)%3
def canon(p):
    u=next(x for x in p if x)
    return tuple(mul(mul(u,u),x) for x in p)
pts=sorted({canon(p) for p in it.product(range(4),repeat=3) if any(p)})
def perm(f): return bytes(pts.index(canon(f(*p))) for p in pts)
def trans(i,j,t):
    def op(*v):
        z=list(v)
        z[i]^=mul(t,v[j])
        return z
    return perm(op)
def disjoint(H):
    return frozenset(i for i,L in enumerate(lines) if L.isdisjoint(H))
def incident(p,q): return (mul(p[0],q[0])^mul(p[1],q[1])^mul(p[2],q[2]))==0
lines=[{i for i,p in enumerate(pts) if incident(p,q)} for q in pts]
s0=frozenset(pts.index(p) for p in [(0,1,0),(0,0,1)]+[(1,a,mul(a,a)) for a in range(4)])
def check_H(H):
    return len(H)==6 and all(len(H&L) in (0,2) for L in lines)
assert len(pts)==21 and check_H(s0)
def act(p): return lambda H:frozenset(p[i] for i in H)
gens=[trans(i,(i+1)%3,t) for i in range(3) for t in (1,2)]
def orbit(H,fs):
    Q=[H]
    S=set(Q)
    for h in Q:
        for f in fs:
            y=f(h)
            if y not in S:
                S.add(y)
                Q.append(y)
    return Q
def table(p): return p+bytes(256-len(p))
def product(p,q): return q.translate(table(p))
def conjug(g,h): return product(product(g,h),inverse(g))
def construct():
    V=orbit(s0,list(map(act,gens)))
    assert len(V)==56 and all(check_H(h) for h in V)
    def induced(f): return bytes(V.index(f(H)) for H in V)
    F=induced(act(perm(lambda a,b,c:(mul(a,a),mul(b,b),mul(c,c)))))
    D=induced(disjoint)
    g=[induced(act(p)) for p in gens]
    idx=bytes(range(56))
    assert product(D,D)==product(F,F)==idx and product(D,F)==product(F,D)
    L=orbit(idx,[lambda h,t=table(p): h.translate(t) for p in g])
    assert len(L)==20160
    check=set(L)
    assert all(conjug(e,h) in check for e in (D,F) for h in g)
    N=[product(t,p) for t in (idx,F,D,product(F,D)) for p in L]
    assert len(set(N))==80640
    A=[{j for j,Y in enumerate(V) if X.isdisjoint(Y)} for X in V]
    assert all(len(a)==10 for a in A)
    for i,j in it.combinations(range(56),2):
        assert len(A[i]&A[j])==(0 if j in A[i] else 2)
    for p in g+[D,F]:
        assert all({p[j] for j in a}==A[p[i]] for i,a in enumerate(A))
    for B in (L,N):
        stab=[p for p in B if p[0]==0]
        assert {p[0] for p in B}==set(range(56))
        for i in range(1,56):
            assert {p[i] for p in stab}==(A[0] if i in A[0] else set(range(1,56))-A[0])
        print('order',len(B),'stabiliser',len(stab),'subdegrees 1 10 45')
    return N,g+[F,D],A,V

def aut(A):
    ns=sorted(A[0])
    w={tuple(sorted(A[0]&A[i])):i for i in set(range(1,56))-A[0]}
    assert len(w)==45
    def v(x,y): return w[min(x,y),max(x,y)]
    # Images of ten neighbours force those of all other vertices.
    requirements=[[] for i in ns]
    for i in range(10):
        for j in range(i):
            for a,b in it.combinations(range(i),2):
                if v(ns[i],ns[j]) in A[v(ns[a],ns[b])]:
                    requirements[i].append((j,a,b))
    totals=Counter()
    def extend(seq):
        i=len(seq)
        totals[i]+=1
        if i==10: return
        for x in ns:
            if x not in seq and all(v(x,seq[j]) in A[v(seq[a],seq[b])] for j,a,b in requirements[i]):
                extend(seq+[x])
    extend([])
    print('automorphism prefix counts',list(totals.values()))
    assert totals[10]==1440

def cycles(p):
    seen=set()
    ls=[]
    for i in range(len(p)):
        if i in seen: continue
        j=i
        k=0
        while j not in seen:
            seen.add(j)
            j=p[j]
            k+=1
        ls.append(k)
    return sorted(Counter(ls).items())
def simple_check(L,g):
    unseen=set(L)
    sizes=[]
    for h in L:
        if h in unseen:
            Q=orbit(h,[lambda x,a=table(t),b=inverse(t): b.translate(table(x)).translate(a) for t in g])
            assert all(p in unseen for p in Q)
            unseen.difference_update(Q)
            sizes.append(len(Q))
    assert not unseen and sizes[0]==1
    sums={1}
    for m in sizes[1:]:
        sums|={x+m for x in sums}
    divisors=sorted(x for x in sums if len(L)%x==0)
    print('L class sizes',sizes,'possible normal subgroup orders',divisors)
    assert divisors==[1,len(L)]
def classes(N,g,A):
    lookup={p:i for i,p in enumerate(N)}
    C=[-1]*len(N)
    data=[]
    for i,h in enumerate(N):
        if C[i]!=-1: continue
        Q=orbit(h,[lambda x,a=table(t),b=inverse(t): bytes(b).translate(table(x)).translate(a) for t in g])
        for p in Q:
            j=lookup[p]
            assert C[j]==-1 and j//20160==i//20160
            C[j]=len(data)
        fixed=sum(x==y for x,y in enumerate(h))
        moved=sum(y in A[x] for x,y in enumerate(h))
        u,r=divmod(2*fixed+8-moved,6)
        assert r==0
        data.append((i,len(Q),i//20160,fixed,moved,u,fixed-1-u,cycles(h)))
    print('id rep size coset fixed adjacent chi20 chi35 cycles inverseClass')
    for c,(i,*ls) in enumerate(data):
        print(c,i,*ls,C[lookup[inverse(N[i])]])
    return bytes(C)

if __name__=='__main__':
    N,g,A,V=construct()
    aut(A)
    simple_check(N[:20160],g[:6])
    C=classes(N,g,A)
    open('N.bin','wb').write(b''.join(N))
    open('A.bin','wb').write(b''.join(bytes(int(j in a) for j in range(56)) for a in A))
    open('C.bin','wb').write(C)
