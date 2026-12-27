"""Paired equilibrium estimates of the signed split at the middle time.
Use OPENBLAS_NUM_THREADS=1. Exact initial laws, finite-step BAOAB thereafter.
"""
import json
import numpy as np
from check_reverse import stiffness, draw


def conditional(rng, K, eps, q, p, n, m, d):
    # Only interior quartics enter the conditional rejection probability.
    I=slice((d+1)*m*m,(n-d)*m*m)
    inv=np.linalg.inv(K[I,I])
    C=np.linalg.cholesky(inv)
    center=q.copy()
    center[:,I]=0
    mean=-(center@K[:,I])@inv
    out=q.copy()
    rest=np.arange(len(q))
    tries=0
    while len(rest):
        y=mean[rest]+rng.standard_normal((len(rest),len(C)))@C.T
        take=np.log(rng.random(len(rest))) < -eps*np.sum(y**4,axis=1)/4
        out[rest[take],I]=y[take]
        tries+=len(rest)
        rest=rest[~take]
    vel=p.copy()
    vel[:,I]=rng.standard_normal((len(p),len(C)))
    return out,vel,tries


def run(n,m,seed,N=3072,coarse=16,batch=96,paired=False):
    rng=np.random.default_rng(seed)
    K=stiffness(n,m)
    chol=np.linalg.cholesky(np.linalg.inv(K))
    eps=n**(-.5)
    face=np.r_[0:m*m,len(K)-m*m:len(K)]
    sign=np.repeat([1.,-1.],m*m)/(2*m)
    times=(1,n,3*n)
    acc=tries=0
    inner=[0,0]
    bags=[]
    assert N%batch==0
    def obs(v):
        x=v[:,face]
        return (x*x)@sign
    def step(state,noise,h):
        a,b,y=state
        y+=.5*h*obs(b)
        b-=.5*h*(a@K+eps*a*a*a)
        a+=.5*h*b
        b[:,face]=np.exp(-h)*b[:,face]+np.sqrt(-np.expm1(-2*h))*noise
        a+=.5*h*b
        b-=.5*h*(a@K+eps*a*a*a)
        y+=.5*h*obs(b)
    for _ in range(N//batch):
        q,p,x,y=draw(rng,batch,chol,eps)
        acc+=x
        tries+=y
        q,p=q[::2],p[::2]
        qq=[q,q]
        pp=[-p,p]
        for d in range(2):
            a,b,t=conditional(rng,K,eps,q,p,n,m,d)
            inner[d]+=t
            qq.append(a)
            pp.append(b)
        if paired:
            qq.extend(qq[2:4])
            pp.extend([-pp[2],-pp[3]])
        count=len(qq)
        pattern=[0,1,1,1]+([0,0] if paired else [])
        states=[[np.vstack(qq),np.vstack(pp),np.zeros(count*batch)] for r in (1,2)]
        bag={}
        for it in range(1,max(times)*coarse+1):
            # Past noise is independent. All three future continuations share noise.
            z=rng.standard_normal((2,2,batch,len(face)))[:,pattern].reshape(2,count*batch,-1)
            h=.5/coarse
            f=np.exp(-h)
            step(states[1],z[0],h)
            step(states[1],z[1],h)
            step(states[0],(f*z[0]+z[1])/np.sqrt(1+f*f),2*h)
            if it%coarse==0 and it//coarse in times:
                t=it//coarse
                for r,(_,_,y) in enumerate(states):
                    past,full,c0,c1,*extra=y.reshape(count,batch)/np.sqrt(2*t)
                    if paired:
                        d0=.5*(past-extra[0])*(full-c0)
                        d1=.5*(past-extra[1])*(full-c1)
                        for k,v in dict(double0=d0,double1=d1,double_gap=d0-d1,
                                        check0=d0-past*(full-c0),check1=d1-past*(full-c1)).items():
                            bag[t,r,k]=v
                    for k,v in dict(full=past*full,outer0=past*c0,outer1=past*c1,
                                    remaining0=past*(full-c0),remaining1=past*(full-c1),
                                    gap=past*(c1-c0),second=past**2).items():
                        bag[t,r,k]=v
        bags.append(bag)
    data={k:np.concatenate([b[k] for b in bags]) for k in bags[0]}
    def stat(x):
        assert np.isfinite(x).all() and len(x)==N
        return [float(x.mean()),float(x.std(ddof=1)/np.sqrt(N))]
    rows=[]
    for t in times:
        row=dict(time=t)
        for a,r,k in data:
            if a==t and r==1:
                c,f=data[t,0,k],data[t,1,k]
                row[k]=dict(fine=stat(f),coarse=stat(c),change=stat(f-c))
        rows.append(row)
    return dict(n=n,M=m,epsilon=eps,seed=seed,N=N,batch=batch,coarse=1/coarse,
                fine=.5/coarse,accepted=acc,tries=tries,conditional_tries=inner,rows=rows)


if __name__=='__main__':
    import sys
    assert sys.argv[1:] in ([],['--refine'],['--paired'],['--paired','--refine'])
    refine='--refine' in sys.argv
    print(json.dumps([run(n,m,6900+10*refine+n,coarse=32 if refine else 16,paired='--paired' in sys.argv)
                      for n,m in ((4,3),(6,4))],indent=2))
