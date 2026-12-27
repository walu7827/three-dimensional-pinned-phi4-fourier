"""Test one positive refresh, not long-delay DC. OPENBLAS_NUM_THREADS=1.
The independent units are Gibbs starts with independent sign/noise histories.
"""
import json
import sys
import numpy as np
from check_reverse import stiffness,draw


def one(n,M,d,N,seed,sub):
    rng=np.random.default_rng(seed)
    K=stiffness(n,M)
    eps=n**(-.5)
    m=M*M
    face=np.r_[0:m,len(K)-m:len(K)]
    q,p,accepted,tried=draw(rng,N,np.linalg.cholesky(np.linalg.inv(K)),eps)
    q,p=q[::2].copy(),p[::2].copy()
    q0,p0=q.copy(),p.copy()
    states=[(q.copy(),p.copy()),(q,p)]
    tau=1/d
    h=tau/(2*sub)
    w=np.exp(-h)
    def step(x,t,z):
        q,p=x
        p-=.5*t*(q@K+eps*q*q*q)
        q+=.5*t*p
        p[:,face]=np.exp(-abs(t))*p[:,face]+np.sqrt(-np.expm1(-2*abs(t)))*z
        q+=.5*t*p
        p-=.5*t*(q@K+eps*q*q*q)
    for _ in range(d**4):
        sign=2*rng.integers(2,size=(N,1))-1
        for side in (1,-1):
            t=side*h*sign
            for j in range(sub):
                a,b=rng.standard_normal((2,N,len(face)))
                step(states[1],t,a)
                step(states[1],t,b)
                step(states[0],2*t,(w*a+b)/np.sqrt(1+w*w))
    def read(x):
        q,p=x
        v=(p[:,m:2*m]-p0[:,m:2*m])/np.sqrt(tau)
        return dict(sq=(v*v).mean(axis=1),char6=np.cos(6*v).mean(axis=1),
                    old_face=(p[:,:m]*p0[:,:m]).mean(axis=1),
                    initial_second=(p0[:,m:2*m]**2).mean(axis=1),
                    second_drift=(p[:,m:2*m]**2-p0[:,m:2*m]**2).mean(axis=1),
                    final_second=(p[:,m:2*m]**2).mean(axis=1))
    def stat(v):
        assert np.isfinite(v).all()
        return [float(v.mean()),float(v.std(ddof=1)/np.sqrt(N))]
    a,b=map(read,states)
    return dict(n=n,M=M,epsilon=eps,N=N,seed=seed,accepted=accepted,tried=tried,
                tau=tau,repetitions=d**4,substeps=[sub,2*sub],
                values={k:dict(coarse=stat(a[k]),fine=stat(b[k]),change=stat(b[k]-a[k])) for k in a})


if __name__=='__main__':
    if sys.argv[1:]==['--refine']:
        print(json.dumps([one(5,3,8,256,72208,8)],indent=2))
        sys.exit(0)
    assert sys.argv[1:] in ([],['--holdout'])
    hold=len(sys.argv)>1
    result=[]
    for d in (4,6,8):
        result.append(one(5 if hold else 4,3,d,256,72000+100*hold+d,4 if hold else 2))
    print(json.dumps(result,indent=2))
