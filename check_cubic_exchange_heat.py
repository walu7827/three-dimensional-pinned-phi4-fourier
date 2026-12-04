"""True 3D equilibrium and two face baths. Measures a cubic-exchange divergence
with two exterior momentum spectators. Conditional integration of this divergence
vanishes for every fixed fit; purity in grade six uses the population cubic projection."""
import json
import numpy as np
from check_section_response import layer
from check_reverse import draw

def run(n,m,dep,seed,N=1536):
    K,e,c,H=layer(n,m);D=m*m;L=len(K);ch=np.linalg.cholesky(np.linalg.inv(K))
    ix=np.arange(L).reshape(n+1,D);I=np.r_[ix[:dep+1].ravel(),ix[-dep-1:].ravel()];O=np.setdiff1d(np.arange(L),I)
    inside=K[np.ix_(I,I)];rmean=-np.linalg.solve(inside,K[np.ix_(I,O)]).T
    root=np.linalg.cholesky(np.linalg.inv(inside));i=ix[dep];l=ix[n-dep];a=ix[dep+1];b=ix[n-dep-1]
    assert not set(a)&set(b)
    bath=np.r_[ix[0],ix[-1]]
    def sample(r,k):
        q,p,*_=draw(r,k,ch,e);return q[::2],p[::2]
    def fit(seed):
        rr=np.random.default_rng(seed);G=np.zeros((L,L));Y=np.zeros((L,2*D))
        # Fit on independent samples. Array rows are held-out trajectories later.
        for _ in range(64):
            q,_=sample(rr,64);G+=q.T@q;Y+=q.T@(q[:,np.r_[i,l]]**3)
        return np.linalg.solve(G,Y)
    fits=[fit(seed+k) for k in (1,2)]
    def copy(r,q):
        out=q.copy();mu=q[:,O]@rmean;todo=np.arange(len(q))
        while len(todo):
            v=mu[todo]+r.normal(size=(len(todo),len(I)))@root.T
            ok=np.log(r.random(len(todo)))<-e*(v**4).sum(1)/4;out[np.ix_(todo[ok],I)]=v[ok];todo=todo[~ok]
        return out
    def src(q,p,cf):
        F=q@K+e*q**3;hh=q@cf;v=q[:,np.r_[i,l]]**3-hh
        der=cf[i,np.arange(D)+D]-cf[l,np.arange(D)]
        terms=p[:,a]*p[:,b]*(F[:,i]*v[:,D:]-F[:,l]*v[:,:D]+der)
        return e*terms.sum(1)/(m*np.sqrt(2))
    def heat(p):return ((p[:,ix[0]]**2-p[:,ix[-1]]**2).sum(1))/(2*m)
    def step(q,p,h,z,physical):
        def F(x):return x@K+e*x**3 if physical else x@H
        p-=h/2*F(q);q+=h*p/2;p[:,bath]=np.exp(-h)*p[:,bath]+np.sqrt(-np.expm1(-2*h))*z;q+=h*p/2;p-=h/2*F(q)
    clocks=n*np.array([.5,1.,2.]);dt=1/32;dec=np.exp(-dt);rng=np.random.default_rng(seed);rows=[];stat=[]
    for _ in range(N//32):
        q,p=sample(rng,32);qc=copy(rng,q);S=np.stack([np.stack([src(y,p,f) for f in fits],axis=1) for y in (q,qc)],axis=1)
        assert S.shape==(32,2,2)
        means=S.mean(2);stat.append(np.c_[means[:,0]**2,means[:,0]*means[:,1]])
        noise=rng.normal(size=(64*n,32,len(bath)));out=[]
        for h,innov in ((dt*2,(dec*noise[::2]+noise[1::2])/np.sqrt(1+dec**2)),(dt,noise)):
            states=[(q.copy(),p.copy()) for _ in range(2)];v=np.zeros((32,3,2));old=np.stack([heat(p),heat(p)],axis=1)
            for t,z in enumerate(innov):
                for use,(x,u) in enumerate(states):step(x,u,h,z,use)
                cur=np.stack([heat(u) for x,u in states],axis=1);v+=h/2*(old[:,None,:]*np.maximum(1-t*h/clocks,0)[None,:,None]+cur[:,None,:]*np.maximum(1-(t+1)*h/clocks,0)[None,:,None]);old=cur
            out.append(v[:,:,:,None,None]*S[:,None,None,:,:])
        rows.append(np.stack(out,axis=1))
    X=np.concatenate(rows);V=X[:,:,:,1]-X[:,:,:,0];Z=np.concatenate(stat)
    def stats(x):return dict(mean=x.mean(0).tolist(),se=(x.std(0,ddof=1)/np.sqrt(len(x))).tolist())
    return dict(n=n,M=m,pair_depth=dep,seed=seed,N=N,independent_training_per_fit=4096,dt=dt,times=clocks.tolist(),
                columns=['original_positions','conditionally_resampled_positions'],static=stats(Z),genuine=stats(X[:,1,:,1].mean(-1)),
                matched_initial_reference=stats(X[:,1,:,0].mean(-1)),difference=stats(V[:,1].mean(-1)),
                step_check=stats((V[:,1]-V[:,0]).mean(-1)),fit_check=stats(V[:,1,:,:,0]-V[:,1,:,:,1]))
if __name__=='__main__':print(json.dumps([run(4,3,0,132430),run(6,3,1,132631)],indent=2))
