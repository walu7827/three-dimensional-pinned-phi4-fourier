"""True 3D open slabs. Estimate static section weights on separate Gibbs
samples; validate the force/stress identity on previously unseen paths."""
import json,numpy as np
from check_reverse import draw
from check_section_response import layer

def case(n,m,seed,count=256):
    K,eps,_,_=layer(n,m);chol=np.linalg.cholesky(np.linalg.inv(K))
    D=m*m;N=n+1;rng=np.random.default_rng(seed);I=np.arange(1,n-1)
    H=K[:D,:D]-np.eye(D) # normal end has one neighbour
    def gram(q):
        dq=np.diff(q.reshape(-1,N,D),axis=1)[:,I]
        diag=(dq**2).mean((0,2))/2;low=(dq[:,1:]*dq[:,:-1]).mean((0,2))/4
        return np.diag(diag)+np.diag(low,1)+np.diag(low,-1)
    qs=[]
    for _ in range(16):
        q,_,*_=draw(rng,32,chol,eps);qs.append(q[::2])
    G=gram(np.concatenate(qs));one=np.ones(len(I));t=np.linalg.solve(G,one)
    a=1/t.sum();w=t*a;face=np.r_[0:D,n*D:(n+1)*D]
    def read(q,p):
        q3=q.reshape(-1,N,D);pp=p.reshape(-1,N,D);d=np.diff(q3,axis=1)
        F=(q@K+eps*q**3).reshape(-1,N,D)
        j=-((pp[:,I]+pp[:,I+1])*d[:,I]).sum(2)/(2*m)
        force=((pp[:,I+1]**2-pp[:,I]**2)-(F[:,I]+F[:,I+1])*d[:,I]).sum(2)/(2*m)
        X=pp**2-q3*(q3@H)-eps*q3**4/2
        stress=(X[:,1:-1]+d[:,:-1]*d[:,1:]).sum(2)/(2*m)
        bulk=-eps*((q3[:,I]+q3[:,I+1])*d[:,I]**3).sum(2)/(4*m)
        pred=np.diff(stress,axis=1)+bulk
        assert np.max(abs(force-pred))<1e-10
        return j@t,force@t,bulk@t, np.diff(stress,axis=1)@t
    def step(q,p,h,z):
        p-=h/2*(q@K+eps*q**3);q+=h/2*p
        p[:,face]=np.exp(-h)*p[:,face]+np.sqrt(-np.expm1(-2*h))*z
        q+=h/2*p;p-=h/2*(q@K+eps*q**3)
    dec=np.exp(-1/32);out=[];gs=[]
    for _ in range(count//32):
        q,p,*_=draw(rng,32,chol,eps);q=q[::2];p=p[::2]
        gs.append(gram(q));j0,f0,v0,s0=read(q,p)
        paths=[(q.copy(),p.copy()) for _ in range(2)]
        old=[f0,f0];sums=np.zeros((2,32))
        for i in range(n*16):
            x,y=rng.normal(size=(2,len(q),len(face)))
            for u,(xq,xp) in enumerate(paths):
                h=1/(16*(1+u))
                for z in ([(dec*x+y)/np.sqrt(1+dec**2)] if u==0 else [x,y]):
                    step(xq,xp,h,z);end,ff,vv,ss=read(xq,xp)
                    sums[u]+=h/2*(old[u]+ff);old[u]=ff
        defects=[read(*state)[0]-j0+sums[u] for u,state in enumerate(paths)]
        out.append(np.stack([f0**2,v0**2,s0**2,2*v0*s0,old[1]*f0,*[d*d for d in defects]],axis=1))
    A=np.concatenate(out);rms=np.sqrt(A[:,-2:].mean(0));assert rms[1]<.43*rms[0]
    return dict(n=n,M=m,eps=eps,seed=seed,training=512,validation=count,physical_time=n,
        dual_weights=t.tolist(),static_weight_residual_on_holdout=float(np.max(abs(np.mean(gs,0)@t-one))),
        columns=['force_square','quartic_square','stress_square','cross','unprojected_force_lag'],
        mean=A[:,:5].mean(0).tolist(),se=(A[:,:5].std(0,ddof=1)/np.sqrt(count)).tolist(),
        current_force_path_identity_rms=rms.tolist())
if __name__=='__main__':print(json.dumps([case(n,m,12100+10*n+m) for n,m in [(6,3),(8,3),(9,4)]],indent=2))
