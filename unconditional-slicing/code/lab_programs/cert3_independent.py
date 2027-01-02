# cert3_independent.py: the laboratory's second program for Proposition 5.3 of paper.tex (numpy).
# Usage: python cert3_independent.py M LEV   (e.g. 2000 12; prints CERTIFIED)
# Same finite statement as prop_finite_check.py and cert3.c. It uses the plain bound
# Phi <= up_i (1-2e+2e^2) + up_k (3-1/e)/2 at the largest possible e (no monotonicity in alpha),
# exact Gauss-Legendre quadrature (3 nodes, exact for the polynomials involved) for g1, g2, g3,
# and pads floating-point results by E = 1e-9 instead of rounding outward.
# Independent check of Proposition 9. Differences from cert3.c: other language, other envelope construction, and the plain bound
# Phi <= up_i*(1-2e+2e^2)+up_k*(3-1/e)/2 with e=min(1,P/sqrt(lo_i lo_k)) (Phi increases in eta and in the coefficients), so Lemma 7 is not used.
import numpy as np, sys, time
X0=0.08; M=int(sys.argv[1]); LEV=int(sys.argv[2]); t0=time.time(); N=2**LEV; E=1e-9
def sq(th,c):                       # g1,g2,g3 from sqrt G = 1-th u (u<c), (1-th c)(1-u)/(1-c): exact Gauss rule, degree<=4
    x,w=np.polynomial.legendre.leggauss(3); x=(x+1)/2; w=w/2; r=[0,0,0]
    for xi,wi in zip(x,w):
        u=c*xi; G=(1-th*u)**2; v=c+(1-c)*xi; H=((1-th*c)*(1-xi))**2
        for k in range(3): r[k]=r[k]+wi*(k+1)*(c*u**k*G+(1-c)*v**k*H)
    return r
edges=np.linspace(1,10/3,N+1); pe=np.linspace(np.sqrt(1+X0)-1e-6,np.sqrt(2.7)+1e-3,2001); Z=np.full((N,2000),-1.)
th=np.arange(M+1)/M
for k in range(M):
    L=sq(th[1:],k/M); U=sq(th[:-1],(k+1)/M)
    p2=U[2]/L[0]**3+E; ok=p2>=1+X0
    if not ok.any(): continue
    p=np.minimum(np.sqrt(p2[ok])+E,np.sqrt(2.7)+E); z=3*U[0][ok]*U[1][ok]/L[2][ok]+E; a0=np.maximum(L[0][ok]/U[2][ok]-E,1); a1=np.minimum(U[0][ok]/L[2][ok]+E,10/3)
    m0=np.clip(np.searchsorted(edges,a0-1e-12)-1,0,N-1); m1=np.clip(np.searchsorted(edges,a1+1e-12)-1,0,N-1); b=np.searchsorted(pe,p)-1
    for s in range((m1-m0).max()+1):
        q=m0+s<=m1; np.maximum.at(Z,(m0[q]+s,b[q]),z[q])
env={LEV:Z}
for l in range(LEV,0,-1): env[l-1]=np.maximum(env[l][0::2],env[l][1::2])
def corners(row):
    i=np.nonzero(row>=0)[0][::-1]
    if len(i)==0: return None
    z=row[i]; keep=np.r_[True,z[1:]>np.maximum.accumulate(z)[:-1]]; return pe[i[keep]+1],z[keep]
C={l:[corners(r) for r in env[l]] for l in env}; print('envelope built',round(time.time()-t0,1),'s')
def dead(l,j,i,k):
    if i>k: i,k=k,i
    P,z=C[l][j]; st=N>>l; li,ui,lk,uk=edges[i*st],edges[(i+1)*st],edges[k*st],edges[(k+1)*st]; s=np.sqrt(li*lk); e=P/s; f=e>=.5-1e-9
    if not f.any(): return True
    e=np.clip(e[f],.5,1); return bool((ui*(1-2*e+2*e*e)+uk*(1.5-.5/e)+z[f]+E).max()<5)
stack=[(0,0,0,0)]; n=0; bad=0
while stack:
    l,a,b,c=stack.pop(); n+=1
    if C[l][a] is None or C[l][b] is None or C[l][c] is None: continue
    if dead(l,a,b,c) or dead(l,b,a,c) or dead(l,c,a,b): continue
    if l==LEV: bad+=1; continue
    stack+=[(l+1,2*a+x,2*b+y,2*c+w) for x in(0,1) for y in(0,1) for w in(0,1) if 2*a+x<=2*b+y<=2*c+w]
    if n>1500000: print('too many'); break
print('M',M,'cells',N,'boxes',n,'unresolved',bad,'CERTIFIED' if bad==0 and not stack else 'NOT CERTIFIED',round(time.time()-t0,1),'s')
