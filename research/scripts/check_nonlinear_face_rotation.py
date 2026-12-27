"""Independent equilibrium paths on each original 3D slab; paired OU innovations
at two BAOAB steps. Measures triangular finite-time signed moments, not DC."""
import json
import numpy as np
from check_section_response import layer
from check_reverse import draw

def run(n,M,seed,count=4096):
    K,e,_,H=layer(n,M);C=np.linalg.inv(H);D=M*M;N=len(K)
    chol=np.linalg.cholesky(np.linalg.inv(K));rg=np.random.default_rng(seed)
    I=np.r_[np.arange(D),np.arange(N-D,N)];sg=np.repeat([1.,-1.],D)
    W=6/M*sg[:,None]*C[I,:]**3;W[np.arange(len(I)),I]=0
    near=I+sg.astype(int)*D;u=W[np.arange(len(I)),near]
    out=[]; tried=0;times=np.array([n,2*n]); h=1/32
    def obs(st):
        q,p=st
        return np.stack([np.sum(p[:,I]*(q@W.T),axis=1),np.sum(p[:,I]*q[:,near]*u,axis=1)],axis=1)
    def step(st,noise,dt):
        q,p=st;p-=dt/2*(q@K+e*q**3);q+=dt/2*p
        p[:,I]=np.exp(-dt)*p[:,I]+np.sqrt(-np.expm1(-2*dt))*noise
        q+=dt/2*p;p-=dt/2*(q@K+e*q**3)
    for _ in range(count//128):
        q,p,_,tries=draw(rg,128,chol,e);tried+=tries;q=q[::2];p=p[::2]
        b0=((p[:,I]**2-1)@sg)/(2*M)
        st=[(q.copy(),p.copy()),(q.copy(),p.copy())];acc=np.zeros((2,2,128,2))
        prev=[obs(k) for k in st]
        for s in range(0,int(times[-1]/h),2):
            z1=rg.standard_normal((128,len(I)));z2=rg.standard_normal(z1.shape)
            zc=(np.exp(-h)*z1+z2)/np.sqrt(1+np.exp(-2*h))
            for a,steps in enumerate([(z1,z2),(zc,)]):
                dt=(a+1)*h
                for k,z in enumerate(steps):
                    t=s*h+k*dt;step(st[a],z,dt);v=obs(st[a])
                    for r,T in enumerate(times):
                        if t<T:
                            acc[a,r]+=dt/2*((1-t/T)*prev[a]+(1-(t+dt)/T)*v)
                    prev[a]=v
        out.append(-acc*b0[None,None,:,None])
    data=np.concatenate(out,axis=2)
    def stats(x):
        return dict(mean=float(x.mean()),se=float(x.std(ddof=1)/np.sqrt(count)))
    return dict(n=n,M=M,epsilon=e,independent=count,seed=seed,proposed=tried,steps=[h,2*h],
        windows=[dict(t=int(t),full=stats(data[0,r,:,0]),adjacent=stats(data[0,r,:,1]),
            residual=stats(data[0,r,:,0]-data[0,r,:,1]),paired_step_difference=stats(data[1,r,:,0]-data[0,r,:,0])) for r,t in enumerate(times)])
if __name__=='__main__':print(json.dumps([run(3,2,5109134),run(5,3,6110134)],indent=2))
