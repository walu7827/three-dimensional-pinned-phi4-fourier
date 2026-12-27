"""Resolve the signed exterior-velocity companion and the static rotation using
true equilibrium moments, then test the result against the full polynomial potential image."""
import json
from functools import lru_cache
import numpy as np
from check_layer_momentum_return import model,powers

def run(e,o):
    N=4;T,p,j,b=model(N,e,o)
    x,w=np.polynomial.hermite.hermgauss(o);x*=np.sqrt(2);w*=np.exp(-e*x**4/4)
    k=np.exp(-.5*(x[:,None]-x)**2)
    vv=w*x[None,:]**np.arange(13)[:,None]
    @lru_cache(None)
    def col(a):return vv[a[0]] if len(a)==1 else (col(a[:-1])@k)*vv[a[-1]]
    z=col((0,)*N).sum()
    @lru_cache(None)
    def mu(a):return 0. if sum(a)%2 else col(a).sum()/z
    q=powers(N,6);ind={a:i for i,a in enumerate(q)};deg=np.array(list(map(sum,q)))
    G=np.array([[mu(tuple(k+l for k,l in zip(a,v))) for v in q] for a in q])
    L=np.linalg.cholesky(G);C=np.linalg.inv(L).T
    def pure(h,d):return C[:,deg==d]@(L.T@h)[deg==d]
    def bump(a,i,delta=1):
        x=list(a);x[i]+=delta;return tuple(x)
    origin=(0,)*N;r=(0,2,0,0)
    def mats(H,D):
        A=D@H;return A,(A+A.T)/2,(A-A.T)/2
    D=np.diag([1.,0.,0.,-1.]);K=np.eye(N)+np.diff(np.eye(N),axis=0).T@np.diff(np.eye(N),axis=0)
    c=np.diag(np.linalg.inv(K))
    for _ in range(100):c=(c+np.diag(np.linalg.inv(K+3*e*np.diag(c))))/2
    A,B,Curl=mats(K+3*e*np.diag(c),D);omega=np.zeros((N,N))
    def vel(v,grade):
        result=np.zeros(len(b))
        for l,h in enumerate(v):
            positions=(p==bump(origin,l)).all(1)&(j==grade)
            result[positions]=(L.T@h)[deg==grade-1]
        return result
    h0=np.zeros((N,len(q)));ha=h0.copy();hb=h0.copy()
    for i in range(N):
        for l in range(N):
            h0[i,ind[bump(r,l)]]+=A[i,l];ha[i,ind[bump(r,l)]]+=Curl[i,l]
            if B[i,l]:hb[1,ind[bump(bump(bump(r,1,-1),i),l)]]+=B[i,l]
    # dr/dq1=2*q1, resulting in the coefficient B[i,l].
    raw=h0-ha+hb  # ordinary gradient of the quartic primitive
    low=np.stack([pure(row,3)-row for row in raw]);LL=np.array([[h[ind[bump(origin,i)]] for i in range(N)] for h in low])
    omega=(LL-LL.T)/2;rot=np.zeros_like(h0)
    for i in range(N):
        for l in range(N):rot[i,ind[bump(origin,l)]]=omega[i,l]
    Q=np.linalg.qr(T[:,p.sum(1)==0],mode='reduced')[0]
    off=lambda y:y-Q@(Q.T@y)
    input=off(vel(h0,4));comm=off(vel(ha,4));outside=off(vel(hb,4));rr=off(vel(rot,2))
    diff=float(np.linalg.norm(input-comm+outside-rr));assert diff<5e-12
    return dict(epsilon=e,order=o,solenoidal_input=float(np.linalg.norm(input)),commutator=float(np.linalg.norm(comm)),
                exterior_velocity=float(np.linalg.norm(outside)),static_rotation=float(np.linalg.norm(rr)),
                signed_error=diff,omitting_exterior=float(np.linalg.norm(input-comm-rr)))
if __name__=='__main__':print(json.dumps([run(.05,96),run(.2,98),run(.2,116)],indent=2))
