"""Physical 3D Gibbs starts and original two-bath trajectories. A position spectator
and two momentum spectators in one selected local 4 -> 6 birth. The lower position
projection is fitted twice on independent Gibbs data, and its sensitivity is reported."""
import json
import numpy as np
from check_reverse import draw
from check_section_response import layer


def run(n,m,k,seed,N=1024,training=4096):
    K,e,c,H=layer(n,m)
    L=len(K); ix=np.arange(L).reshape(n+1,m,m); I=np.r_[ix[0].ravel(),ix[-1].ravel()]
    O=np.setdiff1d(np.arange(L),I); C=np.linalg.cholesky(np.linalg.inv(K))
    sk=K[np.ix_(I,I)]; mm=-np.linalg.solve(sk,K[np.ix_(I,O)]).T; root=np.linalg.cholesky(np.linalg.inv(sk))
    ids=np.triu_indices(L)
    def xy(q):
        return np.column_stack([np.ones(len(q)),q[:,ids[0]]*q[:,ids[1]]]),q[:,0]**3*q[:,ix[k,0,0]]
    def sample(r,N):
        q,p,*_=draw(r,N,C,e)
        return q[::2],p[::2]
    def fit(seed):
        r=np.random.default_rng(seed); dim=1+len(ids[0]);A=np.zeros((dim,dim));b=np.zeros(dim)
        for _ in range(training//64):
            q,_=sample(r,64);X,y=xy(q);A+=X.T@X;b+=X.T@y
        return np.linalg.solve(A,b)
    cf=np.stack([fit(seed+1),fit(seed+2)],axis=1)
    def copy(r,q):
        u=q.copy(); mu=q[:,O]@mm; todo=np.arange(len(q))
        while len(todo):
            y=mu[todo]+r.normal(size=(len(todo),len(I)))@root.T
            ok=np.log(r.random(len(y))) < -e*np.sum(y**4,axis=1)/4
            u[np.ix_(todo[ok],I)]=y[ok];todo=todo[~ok]
        return u
    def src(q,p):
        x=q.reshape(-1,n+1,m,m);v=p.reshape(x.shape)
        ans=np.zeros((len(x),2))
        for z in range(m):
            for w in range(m):
                for sig in (1,-1):
                    xx=np.roll(x[:,::sig],(-z,-w),axis=(2,3)).reshape(-1,L)
                    X,y=xy(xx)
                    ans+=sig*(v[:,::sig][:,1,z,w]**2-1)[:,None]*(y[:,None]-X@cf)
        return e*ans/(m*np.sqrt(2))
    dt=1/32;clock=n*np.array([.5,1.,2.]);dec=np.exp(-dt)
    def trial(x,p,h,z,physical):
        def F(x):return x@K+e*x**3 if physical else x@H
        p-=h/2*F(x);x+=h*p/2;p[:,I]=np.exp(-h)*p[:,I]+np.sqrt(-np.expm1(-2*h))*z;x+=h*p/2;p-=h/2*F(x)
    def heat(v):return ((v[:,ix[0].ravel()]**2-v[:,ix[-1].ravel()]**2).sum(1))/(2*m)
    rng=np.random.default_rng(seed);ans=[];stat=[]
    for _ in range(N//32):
        q,p=sample(rng,32);qc=copy(rng,q);Y=np.stack([src(q,p),src(qc,p)],axis=2)
        Z=Y.mean(1);stat.append(np.c_[Z[:,0]**2,Z[:,0]*Z[:,1]])
        noise=rng.normal(size=(64*n,32,len(I)))
        out=[]
        for h,innov in [(2*dt,(dec*noise[::2]+noise[1::2])/np.sqrt(1+dec**2)),(dt,noise)]:
            states=[(q.copy(),p.copy()) for _ in range(2)]
            a=np.zeros((32,3,2));old=np.stack([heat(p),heat(p)],axis=1)
            for t,z in enumerate(innov):
                for s,(xx,v) in enumerate(states):trial(xx,v,h,z,s)
                cur=np.stack([heat(v) for xx,v in states],axis=1)
                a+=h/2*(old[:,None,:]*np.maximum(1-t*h/clock,0)[None,:,None]+cur[:,None,:]*np.maximum(1-(t+1)*h/clock,0)[None,:,None])
                old=cur
            out.append(a[:,:,:,None,None]*Y[:,None,None,:,:])
        ans.append(np.stack(out,axis=1))
    X=np.concatenate(ans);Z=np.concatenate(stat)
    def stats(x):return dict(mean=x.mean(0).tolist(),se=(x.std(0,ddof=1)/np.sqrt(len(x))).tolist())
    A=X[:,:,:,1]-X[:,:,:,0]
    return dict(n=n,M=m,epsilon=e,position_spectator_depth=k,momentum_spectator_depth=1,seed=seed,
                training_per_fit=training,independent_paths=N,dt=dt,times=clock.tolist(),
                columns=['original_initial_positions','conditionally_resampled_shell'],static=stats(Z),
                actual=stats(X[:,1,:,1].mean(2)),matched_initial_hartree=stats(X[:,1,:,0].mean(2)),
                actual_minus_matched_reference=stats(A[:,1].mean(2)),
                fine_minus_coarse=stats((A[:,1]-A[:,0]).mean(2)),fit_one_minus_two=stats(A[:,1,:,0]-A[:,1,:,1]))
if __name__=='__main__':
    print(json.dumps([run(3,2,1,131321),run(5,2,2,131522)],indent=2))
