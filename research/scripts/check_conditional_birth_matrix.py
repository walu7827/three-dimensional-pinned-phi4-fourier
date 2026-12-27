"""Conditional integration on two boundary layers of a four-layer single column.
Pure-position birth independently via conditional force integration by parts."""
import json, itertools, math
from functools import lru_cache
import numpy as np
from check_layer_momentum_return import powers,model

def calc(e,order):
    N=4;d=6;q=powers(N,d);ix={a:i for i,a in enumerate(q)};degree=np.array(list(map(sum,q)))
    x,w=np.polynomial.hermite.hermgauss(order);x*=np.sqrt(2);w*=np.exp(-e*x**4/4)
    link=np.exp(-.5*(x[:,None]-x)**2)
    cell=(w*x[None,:]**np.arange(13)[:,None])@link
    pi=(w*cell[0])[:,None]*link*(w*cell[0]);pi/=pi.sum();cell=cell/cell[:1]
    def moments(a):
        i,j,k,l=a;return (cell[i]*x**j)[:,None]*(cell[l]*x**k)
    @lru_cache(None)
    def mean(a):return 0. if sum(a)%2 else float((pi*moments(a)).sum())
    G=np.array([[mean(tuple(i+j for i,j in zip(a,b))) for b in q] for a in q])
    C=np.linalg.inv(np.linalg.cholesky(G)).T
    R=np.stack([moments(a).ravel() for a in q],axis=1)
    Z=R@C;F=Z.T@(pi.ravel()[:,None]*Z)
    # Orthogonal quartic input p0 times a pure position cubic. The first test
    # emphasizes a local triple, the second includes exterior position spectators.
    rng=np.random.default_rng(13049);probe=[]
    for kind in (0,1):
        f=np.zeros(len(q))
        if not kind:f[ix[(3,0,0,0)]]=1.;f[ix[(1,0,0,0)]]=-mean((4,0,0,0))/mean((2,0,0,0))
        else:f=C[:,degree==3]@rng.normal(size=(degree==3).sum())
        # Ensure pure cubic relative to the full multivariate position Gram.
        f-=C[:,degree<3]@(C[:,degree<3].T@G@f);f/=np.sqrt(f@G@f)
        y=np.zeros_like(f);c=np.zeros_like(f)
        for a,aa in zip(q,f):
            if not aa or sum(a)>3:continue
            def add(v,i,k,s):
                t=list(a);t[i]+=k;v[ix[tuple(t)]]+=s*aa
            add(y,0,3,e);add(c,0,1,-2);add(c,1,1,1)
            if a[0]:add(c,0,-1,a[0])
        low=C[:,degree<=4]@(C[:,degree<=4].T@G@y)
        full=R@(y-low);ibp=R@(c-low)
        EH=np.stack([moments(a).ravel() for a in q if a[0]==a[3]==0 and sum(a)<=4],axis=1)
        err=np.sqrt(pi.ravel()@((full-ibp)**2));norm=np.sqrt(pi.ravel()@(full**2))
        assert err<2e-8 and np.linalg.norm(EH.T@(pi.ravel()*full))<1e-8
        probe.append(dict(size=norm,ibp_rms=err,relative=norm/np.sqrt((y-low)@G@(y-low))))
    T,p,deg,b=model(4,e,order);k=np.flatnonzero(deg<=4);j=np.flatnonzero(deg==6);lp=(p[:,[0,3]].sum(1)>0)
    A=np.zeros_like(T)
    for a in map(tuple,np.unique(p[~lp],axis=0)):
        jj=np.flatnonzero((p==a).all(1))
        qi=np.flatnonzero(((degree+sum(a))%2==0)&(degree+sum(a)<=6)&(degree+sum(a)>0))
        A[np.ix_(jj,jj)]=F[np.ix_(qi,qi)]
    up=np.where((deg==6)[:,None]&(deg==4)[None,:],T,0);V=up*lp[None,:]
    FY=A@V;delta=V-FY;S=T-(delta-delta.T)
    psg=(-1.)**p.sum(1);rows=[]
    for z in (0.,.1):
        sol=lambda B,d:np.linalg.solve(B+z*np.eye(len(B)),d)
        x=sol(T,b);s=sol(S,b);lo=sol(S[np.ix_(k,k)],b[k]);ww=np.zeros(len(b))
        ww[j]=(up-V+FY)[np.ix_(j,k)]@lo
        check=b[k]@lo
        err=abs(b@s-check-(psg*ww)@sol(S,ww))
        assert err<2e-10
        sx=sol(T-(V-V.T),b)
        rows.append(dict(width=z,original=float(.5-b@x),conditional=float(.5-b@s),
                         dropped=float(.5-b@sx),identity_error=float(err)))
    return dict(e=e,order=order,probes=probe,low_block_change=np.linalg.norm((FY-FY.T)[np.ix_(k,k)]),rows=rows)
if __name__=='__main__':print(json.dumps([calc(.22,74),calc(.22,98),calc(.37,96)],indent=2))
