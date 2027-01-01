#!/usr/bin/env python3
"""Numerical sanity checks for the note on the seventh problem of Busemann and Petty.

These checks do not prove the theorem. They test the two inequalities on which the proof rests:
the calibration bound J(K) >= (2/tau)(m(2 tau) - m(tau)) for polyhedra in R^3, and the central limit
theorem for the inner product of two independent points. Needs numpy and scipy; under a minute.
"""
import itertools
import numpy as np
from scipy.spatial import ConvexHull

rng = np.random.default_rng(1)
phi = (1 + 5 ** .5) / 2
bad = 0
def report(name, ok, text=""):
    global bad
    bad += not ok
    print(("ok   " if ok else "FAIL ") + name + ("  " + text if text else ""))

def cyc(v): return [v,(v[2],v[0],v[1]),(v[1],v[2],v[0])]
def icosidod():
    S=set()
    for s in (1,-1): S|=set(cyc((s*phi,0,0)))
    for a,b,c in itertools.product((1,-1),repeat=3): S|=set(cyc((a/2,b*phi**2/2,c*phi/2)))
    return np.array(sorted(S))
cube=np.array(list(itertools.product((-1,1),repeat=3)),float); octa=np.vstack([np.eye(3),-np.eye(3)])
rd=np.vstack([cube,2*octa])          # rhombic dodecahedron
def edges_facets(V):
    H=ConvexHull(V); d={}
    for eq,s in zip(H.equations,H.simplices): d.setdefault(tuple(np.round(eq,8)),set()).update(s)
    E=set()
    for i,A in enumerate(d.values()):
        for j,B in enumerate(d.values()):
            if i<j and len(A&B)==2: E.add(tuple(sorted(A&B)))
    return H,d,np.array(sorted(E))
def sect(V,E,u):                      # areas of the sections K cap u^perp for the rows of u
    u=u/np.linalg.norm(u,axis=1,keepdims=True); a=u@V[E[:,0]].T; b=u@V[E[:,1]].T
    hit=(a*b<0); t=np.where(hit,a/np.where(hit,a-b,1),0); P=V[E[:,0]][None]+t[...,None]*(V[E[:,1]]-V[E[:,0]])[None]
    h=np.eye(3)[np.argmin(abs(u),axis=1)]; e1=np.cross(u,h); e1/=np.linalg.norm(e1,axis=1,keepdims=True); e2=np.cross(u,e1)
    x=np.einsum('mek,mk->me',P,e1); y=np.einsum('mek,mk->me',P,e2); th=np.where(hit,np.arctan2(y,x),np.inf); o=np.argsort(th,axis=1)
    x=np.take_along_axis(x,o,1); y=np.take_along_axis(y,o,1); k=hit.sum(1); r=np.arange(len(u)); A=np.zeros(len(u))
    for j in range(E.shape[0]):
        n1=np.where(j+1<k,j+1,0); m=j<k; A+=np.where(m,x[r,j]*y[r,n1]-x[r,n1]*y[r,j],0)
    return A/2
def J(V):
    H,d,E=edges_facets(V); s=0
    for eq,idx in d.items():
        nu=np.array(eq[:3]); P=V[sorted(idx)]; c=P.mean(0); h=np.eye(3)[np.argmin(abs(nu))]; e1=np.cross(nu,h); e1/=np.linalg.norm(e1); e2=np.cross(nu,e1)
        q=np.c_[(P-c)@e1,(P-c)@e2]; q=q[np.argsort(np.arctan2(q[:,1],q[:,0]))]; r=np.roll(q,-1,0); F=.5*abs((q[:,0]*r[:,1]-q[:,1]*r[:,0]).sum())
        s+=F/sect(V,E,(nu+1e-7*rng.normal(size=3))[None])[0]
    return s
def sample(V,H,m):
    out=[]; lo,hi=V.min(0),V.max(0)
    while sum(map(len,out))<m:
        x=rng.uniform(lo,hi,(m,3)); out.append(x[(x @ H.equations[:,:3].T+H.equations[:,3]<=0).all(1)])
    return np.vstack(out)[:m]

# 1. Calibration: the right-hand side never exceeds J, up to four standard errors.
for name,V,exact in [('cube',cube,6),('octahedron',octa,16/3),('rhombic dodecahedron',rd,4),('icosidodecahedron',icosidod(),3.9565)]:
    H,d,E=edges_facets(V); m=60000; X=sample(V,H,m); W=np.linalg.inv(np.linalg.cholesky(np.cov(X.T))); V=V@W.T; X=X@W.T; H,d,E=edges_facets(V)
    n=lambda x: H.volume*np.linalg.norm(x,axis=1)/sect(V,E,x); G=rng.normal(size=(m,3)); j=J(V); ok=abs(j-exact)<1e-3; r=[]
    for tau in (.02,.1,.5,1.):
        z=(n(X+np.sqrt(2*tau)*G)-n(X+np.sqrt(tau)*G)+n(X-np.sqrt(2*tau)*G)-n(X-np.sqrt(tau)*G))/tau; e=z.std()/m**.5
        ok&=z.mean()-4*e<=j; r.append('%g: %.3f+-%.3f'%(tau,z.mean(),e))
    report('calibration, %s'%name,ok,'J=%.4f, bounds for tau = '%j+', '.join(r))

# 2. Central limit theorem: sqrt(n) |E cos(s<Y,W>/sqrt n) - exp(-s^2/2)| stays bounded.
def cross(n,m): # uniform in the cross-polytope, in isotropic position
    E=rng.exponential(size=(m,n+1)); X=E[:,:n]/E.sum(1,keepdims=True)*rng.choice([-1,1],(m,n)); return X*np.sqrt((n+1)*(n+2)/2)
def cube(n,m): return rng.uniform(-3**.5,3**.5,(m,n))
def ball(n,m): g=rng.normal(size=(m,n)); return g/np.linalg.norm(g,axis=1,keepdims=True)*rng.random((m,1))**(1/n)*np.sqrt(n+2)
def mix(n,m): # product of a cross-polytope and a cube
    k=n//2; return np.hstack([cross(k,m),cube(n-k,m)])
s=np.array([.5,1,2,3])
for name,f in [('cross-polytope',cross),('cube',cube),('ball',ball),('product',mix)]:
    top=[]
    for n in (10,40,160):
        m=100000//max(1,n//20); acc=np.zeros(4); N=0
        for _ in range(4): S=(f(n,m)*f(n,m)).sum(1)/n**.5; acc+=np.cos(np.outer(S,s)).sum(0); N+=m
        top.append((np.abs(acc/N-np.exp(-s**2/2)).max()-3/N**.5)*n**.5)
    report('central limit theorem, %s'%name,max(top)<1,'sqrt(n) * deviation (noise removed), n = 10, 40, 160: '+', '.join('%.3f'%max(0,t) for t in top))
print('all checks passed' if not bad else '%d checks FAILED'%bad)
raise SystemExit(bad>0)
