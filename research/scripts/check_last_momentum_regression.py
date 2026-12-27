"""Deterministic conditional mean vs its best linear prediction for an actual
quartic chain. Two central sites remain outside the two conditioned strips."""
import json
import numpy as np
from functools import lru_cache

def calc(N,e,order):
    m=(N-4)//2;O=[m+1,m+2];I=[i for i in range(N) if i not in O]
    q,w=np.polynomial.hermite.hermgauss(order);q*=np.sqrt(2);w*=np.exp(-e*q**4/4);kk=np.exp(-.5*(q[:,None]-q)**2)
    @lru_cache(None)
    def half(a):
        u=np.ones(order)
        for p in a:u=(u*w*q**p)@kk
        return u
    n=m+1;one=(0,)*n;mar=half(one);pi=(mar*w)[:,None]*kk*(mar*w);pi/=pi.sum()
    X=np.broadcast_to(q[:,None],pi.shape);Y=X.T
    def cond(a):return (half(tuple(a[:n]))/mar*q**a[n])[:,None]*(half(tuple(a[:n+1:-1]))/mar*q**a[n+1])
    def powat(i,r):v=np.zeros(N,dtype=int);v[i]=r;return v
    eye=np.eye(N,dtype=int);M=np.stack([cond(a).ravel() for a in eye],axis=1)
    G=np.array([[np.sum(pi*cond(a+b)) for a in eye] for b in eye]);G=(G+G.T)/2
    P=np.linalg.inv(G);A=np.linalg.solve(G[np.ix_(O,O)],G[np.ix_(O,I)]);delta=M[:,I]-M[:,O]@A
    C=M@P[:,I];assert np.linalg.norm(C-delta@P[np.ix_(I,I)])<2e-9
    K=np.eye(N)+np.diff(np.eye(N),axis=0).T@np.diff(np.eye(N),axis=0)
    def norm(x):return float(np.sqrt(pi.ravel()@x**2))
    rows=[]
    for i in (0,m) if m else (0,):
        b=powat(i,3);n3=np.array([np.sum(pi*cond(b+a)) for a in eye]);coef=n3@P
        residual=cond(b).ravel()-M@coef
        err=norm(e*residual+C[:,I.index(i)]);assert err<2e-8
        rows.append(dict(depth=i,distance=m+1-i,conditional_force_norm=norm(residual),identity_error=err,
                         nonlinear_mean_rms=norm(delta[:,I.index(i)])))
    return dict(N=N,epsilon=e,order=order,rows=rows)
def harmonic():
    rows=[]
    for m,M in [(1,3),(3,7),(6,12)]:
        k=np.arange(M)*2*np.pi/M;mass=(5-2*np.cos(k[:,None])-2*np.cos(k)).ravel()
        errs=[];ev=[]
        for h in mass:
            a=np.arccosh(1+h/2);v=np.arange(m+1)
            A=np.diag([h+1]+[h+2]*m)-np.diag(np.ones(m),1)-np.diag(np.ones(m),-1)
            exact=np.linalg.solve(A,np.eye(m+1)[:,-1]);zz=np.cosh((v+.5)*a)/np.cosh((m+1.5)*a)
            errs.append(max(abs(exact-zz)));ev.append(zz[0])
        assert max(errs)<1e-13
        rows.append(dict(depth=m,M=M,error=max(errs),max_three_factors=float(max(ev)**3)))
    return rows
if __name__=='__main__':print(json.dumps(dict(actual=[calc(N,e,o) for N,e,o in [(6,.3,76),(6,.3,104),(8,.3,94),(12,.3,94),(8,.06,94),(8,.006,94)]],harmonic=harmonic()),indent=2))
