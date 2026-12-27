"""R111. Compact physical flights in actual slabs, measured on the specified Hartree force Z."""
import json
import numpy as np
from check_reverse import draw
from check_interior_heat import reference


def run(n,m,seed,count=384,updates=12):
    eps=n**-.5;K,Kh,c,A,C,defect=reference(n,m,eps);V=len(K);D=m*m
    chol=np.linalg.cholesky(np.linalg.inv(K));rng=np.random.default_rng(seed)
    face=np.r_[np.arange(D),np.arange(V-D,V)]
    def obs(q,p):
        vel=p.copy();vel[:,face]=0
        chi=q**3-3*c*q
        return (-2*eps/m)*np.column_stack([np.sum(chi*(q@C[:V,V:]),axis=1),
                                            np.sum(chi*(vel@C[V:,V:]),axis=1)])
    def step(q,p,h,z):
        p=p-h/2*(q@K+eps*q**3);q=q+h/2*p
        p[:,face]=np.exp(-h)*p[:,face]+np.sqrt(-np.expm1(-2*h))*z
        q=q+h/2*p;p=p-h/2*(q@K+eps*q**3)
        return q,p
    records=[[],[]];moves=0
    for i in range(count//48):
        q,p,*_=draw(rng,48,chol,eps);q=q[::2];p=p[::2]
        st=[(q.copy(),p.copy()),(q.copy(),p.copy())]
        hist=[[obs(q,p)],[obs(q,p)]]
        for j in range(updates):
            go=rng.random(48)<.5;moves+=int(go.sum())
            sig=rng.choice([-1.,1.],size=(48,1));h=(rng.uniform(n,2*n,(48,1))*go[:,None])/64
            bath=rng.normal(size=(48,len(face)))
            for q,p in st:p[:,face]=bath;p*=sig
            for k in range(64):
                u,v=rng.normal(size=(2,48,len(face)));a=np.exp(-h/2)
                z=(a*u+v)/np.sqrt(1+a*a)
                st[0]=step(*st[0],h,z);st[1]=step(*step(*st[1],h/2,u),h/2,v)
            for ix,(q,p) in enumerate(st):
                p*=sig;hist[ix].append(obs(q,p))
        for ix in range(2):records[ix].append(np.stack(hist[ix],axis=1))
    out=[]
    for ix,items in enumerate(records):
        x=np.concatenate(items,axis=0);tst=[]
        for k in (1,3,6,12):
            # Individual start is the independent sampling unit. Means vanish by reflection.
            cor=np.mean(x[:,:-k]*x[:,k:],axis=1);avg=(np.sum(x[:,:k],axis=1)**2)/k
            tst.append(dict(k=k,cov=cor.mean(axis=0).tolist(),se_cov=(cor.std(axis=0,ddof=1)/np.sqrt(count)).tolist(),
                            variance_per_step=avg.mean(axis=0).tolist(),
                            se_variance=(avg.std(axis=0,ddof=1)/np.sqrt(count)).tolist()))
        out.append(dict(integration_steps=(64,128)[ix],levels=tst))
    return dict(n=n,M=m,epsilon=eps,seed=seed,independent_chains=count,total_updates=updates,
                moving_steps=moves,observable='even and odd parts of P0 Z from R106 (2617), not R99 trial residual',
                rows=out)


if __name__=='__main__':
    print(json.dumps([run(3,3,111303),run(5,3,111503)],indent=2))
