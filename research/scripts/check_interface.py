"""Original nonlinear slabs. Split the last layer by revealing positions before momenta.
Uses check_interior's exact Gibbs samplers. OPENBLAS_NUM_THREADS=1.
"""
import json
import numpy as np
from check_interior import stiffness, draw, conditional


def run(n,m,seed,coarse,N=2048,batch=64):
    rng=np.random.default_rng(seed)
    K=stiffness(n,m)
    chol=np.linalg.cholesky(np.linalg.inv(K))
    eps=1/np.sqrt(n)
    face=np.r_[0:m*m,len(K)-m*m:len(K)]
    sign=np.repeat([1.,-1.],m*m)/(2*m)
    times=(1,n,2*n,3*n)
    total=tries=inner=0
    records=[]
    assert N%batch==0 and n%2==0

    def step(state,noise,h):
        q,p,a=state
        x=p[:,face]
        a+=.5*h*((x*x)@sign)
        p-=.5*h*(q@K+eps*q*q*q)
        q+=.5*h*p
        p[:,face]=np.exp(-h)*p[:,face]+np.sqrt(-np.expm1(-2*h))*noise
        q+=.5*h*p
        p-=.5*h*(q@K+eps*q*q*q)
        x=p[:,face]
        a+=.5*h*((x*x)@sign)

    for _ in range(N//batch):
        q,p,acc,tr=draw(rng,batch,chol,eps)
        total+=acc
        tries+=tr
        q,p=q[::2],p[::2]
        q1,p1,tr=conditional(rng,K,eps,q,p,n,m,n//2-1)
        inner+=tr
        # Original, independently resampled center, only center momenta replaced.
        # Use same new momenta in the two replicas. Future and past use independent noise.
        qq=np.vstack([q,q1,q])
        pp=np.vstack([p,p1,p1])
        states=[[np.vstack([qq,qq]),np.vstack([pp,-pp]),np.zeros(6*batch)] for _ in range(2)]
        samples={}
        for it in range(1,max(times)*coarse+1):
            z=rng.standard_normal((2,2,batch,len(face)))[:,[0,0,0,1,1,1]].reshape(2,6*batch,-1)
            h=.5/coarse
            w=np.exp(-h)
            step(states[1],z[0],h)
            step(states[1],z[1],h)
            step(states[0],(w*z[0]+z[1])/np.sqrt(1+w*w),2*h)
            if it%coarse==0 and it//coarse in times:
                t=it//coarse
                for j,(_,_,a) in enumerate(states):
                    x,y,z0,X,Y,Z=a.reshape(6,batch)/(2*np.sqrt(t))
                    all_delta=(x-y)*(X-Y)
                    momentum=(x-z0)*(X-Z)
                    # Subtract the momentum increment from the full center increment.
                    # Here y and z0 share the same new p, so use subtraction for q.
                    for name,v in dict(both=all_delta,position=all_delta-momentum,
                                       momentum=momentum).items():
                        samples[t,j,name]=v
        records.append(samples)
    def stat(x):
        assert len(x)==N and np.isfinite(x).all()
        return [float(x.mean()),float(x.std(ddof=1)/np.sqrt(N))]
    rows=[]
    for t in times:
        row=dict(time=t)
        for name in ('both','position','momentum'):
            c,f=[np.concatenate([r[t,j,name] for r in records]) for j in range(2)]
            row[name]=dict(coarse=stat(c),fine=stat(f),change=stat(f-c))
        rows.append(row)
    return dict(n=n,M=m,epsilon=eps,seed=seed,N=N,batch=batch,accepted=total,
                tries=tries,conditional_tries=inner,coarse_dt=1/coarse,rows=rows)


if __name__=='__main__':
    import sys
    assert sys.argv[1:] in ([],['--refine'])
    refine=bool(sys.argv[1:])
    print(json.dumps([run(n,m,7000+10*refine+n,32 if refine else 16)
                      for n,m in ((4,3),(6,4))],indent=2))
