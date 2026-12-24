"""Search (not part of the proof). Blocks (k,be;N), N=k+be, |x_i|=R in R^(k-1), G=Q2-(1-|x_i-x_j|)^2/2 (diag Q2) must be PSD with k-dim kernel.
Newton on V^T G V=0 (V = lowest k eigenvectors), then R is pushed down along the solution set.
python3 minr.py k be Q2 tries seed [out]"""
import sys, numpy as np, json
from fractions import Fraction
k,be=int(sys.argv[1]),int(sys.argv[2]); Q2=float(Fraction(sys.argv[3])); T=int(sys.argv[4]); rng=np.random.default_rng(int(sys.argv[5])); al=k-1; N=k+be
STOP=float(sys.argv[7]) if len(sys.argv)>7 else .39; sig=1-(2*Q2)**.5; Rm=sig/2**.5; iu=np.triu_indices(k); ne=len(iu[0])
def G(U,R):
    X=R*U; D=X[:,None]-X[None]; r=np.sqrt((D**2).sum(2)); g=Q2-.5*(1-r)**2; np.fill_diagonal(g,Q2); return g,r,D
def lin(U,R):
    g,r,D=G(U,R); w,V=np.linalg.eigh(g); V0=V[:,:k]; F=np.diag(w[:k])[iu]
    ri=r+np.eye(N); E=(1-r)/ri; np.fill_diagonal(E,0)
    # dG_ij = E_ij D_ij.(dx_i-dx_j); d(V^T G V)_{pq} = sum_i dx_i . sum_j E_ij D_ij (V_ip V_jq + V_jp V_iq)
    H=np.einsum('ij,ijd,jq->iqd',E,D,V0); J=np.einsum('ip,iqd->pqid',V0,H); J=J+J.transpose(1,0,2,3); J=J[iu]     # ne x N x al  wrt dx
    JR=np.einsum('eid,id->e',J,U); JU=R*(J-np.einsum('eid,id->ei',J,U)[:,:,None]*U[None])
    return F,JU.reshape(ne,-1),JR,w
def step(U,R,dU,dR):
    U=U+dU; return U/np.linalg.norm(U,axis=1)[:,None],R+dR
def newton(U,R,fixR,it=40,sc=.3):
    for _ in range(it):
        F,JU,JR,w=lin(U,R); n=np.abs(F).max()
        if n<1e-14: break
        A=JU if fixR else np.hstack([JU,JR[:,None]*sc]); s=-np.linalg.lstsq(A,F,rcond=1e-11)[0]
        m=np.abs(s[:N*al]).max(); h=min(1,.3/m)
        s=s*h; U,R=step(U,R,s[:N*al].reshape(N,al),0 if fixR else s[-1]*sc)
        if not .05*Rm<R<3*Rm: return None
    F,JU,JR,w=lin(U,R)
    return (U,R,w) if np.abs(F).max()<1e-12 else None
def run():
    U=rng.normal(size=(N,al)); U/=np.linalg.norm(U,axis=1)[:,None]; z=newton(U,Rm*rng.uniform(.8,1.1),False,60)
    if z is None or z[2][k]<1e-4: return None
    U,R,w=z; dl=.02; R0.append(round(R/sig,3))
    for _ in range(400):
        ok=newton(U,R*(1-dl),True,12)
        if ok is None or ok[2][k]<1e-3:
            dl/=2
            if dl<2e-5: break
            continue
        U,R,w=ok; dl=min(.02,dl*1.3)
        if R<STOP*sig: break
    return U,R,w
best=None; c=0; R0=[]
for t in range(T):
    try: z=run()
    except np.linalg.LinAlgError: z=None
    if z is None: continue
    c+=1
    if best is None or (z[1]<best[1] if STOP<.4 else z[2][k]>best[2][k]): best=z
print('R/sigma first found',sorted(R0))
if best:
    U,R,w=best; r=G(U,R)[1]+np.eye(N); print('k=%d be=%d N=%d Q2=%s: %d/%d, min R/sigma=%.5f %s next eig %.4f min dist/R %.4f'%(k,be,N,sys.argv[3],c,T,R/sig,'OK' if R<Rm else 'too big',w[k],r.min()/R),flush=True)
    if len(sys.argv)>6: json.dump(dict(k=k,be=be,Q2=sys.argv[3],R=R,U=U.tolist()),open(sys.argv[6],'w'))
else: print('k=%d be=%d Q2=%s: none of %d'%(k,be,sys.argv[3],T),flush=True)
