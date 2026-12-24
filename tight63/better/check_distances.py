# Independent check (different method: 50-digit Decimal Gram-Schmidt, no shared code): minimal chordal distance.
import sys, itertools
from decimal import Decimal as D, getcontext
getcontext().prec=50
def load(p):
    return [[D(t) for t in l.split(',')] for l in open(p) if l.strip()]
def gs(B):
    Q=[]
    for v in B:
        v=list(v)
        for _ in range(2):
            for q in Q:
                s=sum(a*b for a,b in zip(v,q)); v=[a-s*b for a,b in zip(v,q)]
        nrm=sum(a*a for a in v).sqrt(); Q.append([a/nrm for a in v])
    return Q
for spec in sys.argv[1:]:
    path,m,n,N=spec.split(':'); m,n,N=int(m),int(n),int(N)
    R=load(path); assert len(R)==n*N and all(len(r)==m for r in R)
    U=[gs(R[n*k:n*k+n]) for k in range(N)]
    lo=D(10); hi=D(-10)
    for i,j in itertools.combinations(range(N),2):
        t=sum(sum(a*b for a,b in zip(u,v))**2 for u in U[i] for v in U[j])
        d=n-t; lo=min(lo,d); hi=max(hi,d)
    bound=D(n*(m-n))/D(m)*D(N)/D(N-1)
    print(f'({m},{n},{N}) min d^2 = {lo:.16f}  max d^2 = {hi:.16f}  bound = {bound:.16f}  gap = {bound-lo:.4e}')
