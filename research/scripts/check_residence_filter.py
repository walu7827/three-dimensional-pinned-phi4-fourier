"""R109. Independent duration histogram in a small Galerkin model assembled from original 3D Gibbs data."""
import json
import numpy as np
from check_reverse import stiffness,draw


def expm(A):
    m=max(0,int(np.ceil(np.log2(1+np.linalg.norm(A,ord=np.inf))))+2);B=A/2**m
    G=np.eye(len(A),dtype=A.dtype);term=G.copy()
    for i in range(1,28):term=term@B/i;G+=term
    for _ in range(m):G=G@G
    return G


def cutoff(x):
    if x<=.5:return 1.
    if x>=1:return 0.
    a=np.exp(-1/(1-x));b=np.exp(-1/(x-.5))
    return a/(a+b)


def run(n,m,seed,count=12288):
    K=stiffness(n,m);eps=n**-.5;N=n+1;D=m*m;V=N*D
    chol=np.linalg.cholesky(np.linalg.inv(K));rng=np.random.default_rng(seed)
    cells=np.repeat(np.arange(N),D);sg=np.sign(n/2-cells);face=(cells==0)|(cells==n)
    terms=[(a,d-a,group) for d in (2,4) for group in (0,1) for a in range(d+1)]
    kk=6;size=len(terms);par=np.array([(-1.)**t[1] for t in terms])
    Gram=np.zeros((size,size));S=Gram.copy();J=S.copy()
    for i in range(0,count,96):
        q,p,*_=draw(rng,96,chol,eps);q=q[::2];p=p[::2];F=[];dq=[];dp=[]
        for a,b,g in terms:
            c=sg*(face==bool(g))
            F.append((q**a*p**b)@c)
            dq.append(a*(q**max(0,a-1)*p**b)*c);dp.append(b*(q**a*p**max(0,b-1))*c)
        F=np.array(F);dq=np.array(dq);dp=np.array(dp)
        Gram+=F@F.T
        B=dp[:,:,face].reshape(size,-1);S+=B@B.T
        B=dq.reshape(size,-1)@dp.reshape(size,-1).T;J+=B-B.T
    Gram=Gram/count*((par[:,None]*par)==1);S=S/count*((par[:,None]*par)==1);J=J/count*((par[:,None]*par)==-1)
    L=np.linalg.inv(np.linalg.cholesky(Gram));T=L@(S+J)@L.T
    P=np.diag(np.r_[np.ones(kk),np.zeros(size-kk)]);Q=np.eye(size)-P
    y=np.zeros(size);y[kk:]=np.cos(np.arange(size-kk));y/=np.linalg.norm(y);x=par*y
    d=n;jump=4.;w=(1+2j)*jump/d
    full=float(x@expm(-d*T)@y);tw=x@expm(-d*(T+w*P))@y
    rows=[]
    for steps in (24,48,96,192):
        dt=d/steps;R=expm(-dt*T/2);zero=R@Q@R;one=R@P@R
        hist=np.zeros((size,steps+1));hist[:,0]=y
        for i in range(steps):
            old=hist.copy();hist=zero@old;hist[:,1:]+=one@old[:,:-1]
        vals=x@hist;t=dt*np.arange(steps+1)
        filt=vals@np.array([cutoff(jump*v/d) for v in t])
        assert abs(vals.sum()-full)<1e-11
        rows.append(dict(steps=steps,unrestricted=float(vals.sum()),smooth_duration_filtered=float(filt),
                         complex_transform_error=float(abs(vals@np.exp(-w*t)-tw)),total_variation=float(abs(vals).sum())))
    levels=1024;y0=y.copy();yw=y.astype(complex);rr=expm(-d*T/levels);rw=expm(-d*(T+w*P)/levels)
    loss0=0.;lossw=0.
    for k in range(levels+1):
        wt=(.5 if k in (0,levels) else 1)*jump/levels
        loss0+=wt*np.linalg.norm(P@y0)**2;lossw+=wt*np.linalg.norm(P@yw)**2
        y0=rr@y0;yw=rw@yw
    assert lossw<=5*loss0+1e-9 and rows[-1]['complex_transform_error']<2e-5
    return dict(n=n,M=m,states=count,seed=seed,quadratic_test_count=kk,quartic_test_count=size-kk,
                projection_rate=jump/d,xi=2.,time=d,auxiliary_integral=float(lossw),
                unmodified_integral=float(loss0),rows=rows)


if __name__=='__main__':
    print(json.dumps([run(3,3,10913),run(5,3,10915)],indent=2))
