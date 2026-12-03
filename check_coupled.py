"""Common-noise energy transfer in the original nonlinear slab and jittered comparison.
Use OPENBLAS_NUM_THREADS=1. Each independent pair has its own stationary clock.
"""
import json
import numpy as np
from check_reverse import stiffness, draw


def group(n, seed, N=2048, coarse=16, batch=128):
    assert N % batch == 0
    rng = np.random.default_rng(seed)
    m = n*n
    K = stiffness(n, n)
    chol = np.linalg.cholesky(np.linalg.inv(K))
    eps = 1/np.sqrt(n)
    face = np.r_[0:m, len(K)-m:len(K)]
    windows = np.array([3, 6, 12])*n*coarse
    Hs = (0, 4, 12)
    allstats = []
    accepted = tries = 0
    for _ in range(N//batch):
        q,p,acc,tr = draw(rng, batch, chol, eps)
        accepted += acc
        tries += tr
        packet = rng.exponential(size=batch)
        for side,i in enumerate((0,len(K)-m)):
            a=p[side::2,i]
            a[:] = np.copysign(np.sqrt(a*a+2*packet), a)
        assert np.max(abs(np.diff(np.sum(p*p,axis=1).reshape(-1,2)))) < 1.e-12
        # One mark per randomly shifted cell. Align fine and coarse interventions.
        hits = {}
        for H in Hs[1:]:
            h = H*coarse
            offset = rng.integers(h,size=batch)
            for j in range(-1,windows[-1]//h+1):
                times = offset+j*h+rng.integers(1,h+1,size=batch)
                for i,t in enumerate(times):
                    if 0<t<=windows[-1]:
                        hits.setdefault(t,{}).setdefault(H,[]).append(i)
        states = {(H,r):[q.copy(),p.copy(),np.zeros((2*batch,4))] for H in Hs for r in (1,2)}
        stats = {}
        for t in range(1,windows[-1]+1):
            x,y=rng.standard_normal((2,batch,2*m))
            f=np.exp(-.5/coarse)
            noises={1:[np.repeat((f*x+y)/np.sqrt(1+f*f),2,axis=0)],
                    2:[np.repeat(z,2,axis=0) for z in (x,y)]}
            for (H,r),(a,b,u) in states.items():
                h=1/(coarse*r)
                for xi in noises[r]:
                    b -= .5*h*(a@K+eps*a*a*a)
                    a += .5*h*b
                    v=b[:,face]
                    w=np.exp(-h)*v+np.sqrt(-np.expm1(-2*h))*xi
                    b[:,face]=w
                    u[:,:2] += .5*((w-v)*(w+v)).reshape(2*batch,2,m).sum(axis=2)
                    a += .5*h*b
                    b -= .5*h*(a@K+eps*a*a*a)
            for H,ids in hits.get(t,{}).items():
                ix=(2*np.asarray(ids)[:,None]+np.arange(2)).ravel()
                w=np.repeat(rng.standard_normal((len(ids),2*m)),2,axis=0)
                for r in (1,2):
                    _,b,u=states[H,r]
                    v=b[np.ix_(ix,face)]
                    b[np.ix_(ix,face)]=w
                    u[ix,2:] += .5*((w-v)*(w+v)).reshape(len(ix),2,m).sum(axis=2)
            if t in windows:
                for (H,r),(a,b,u) in states.items():
                    l,right,jl,jr=((u[::2]-u[1::2])/2).T
                    dq=a[::2]-a[1::2]
                    dp=b[::2]-b[1::2]
                    vals=dict(right=right,net=(right-l)/2,jump=(jr-jl)/2,
                              dist2=np.sum(dp*dp+dq*(dq@K),axis=1))
                    for k,v in vals.items():
                        stats[H,r,t//(n*coarse),k]=v.copy()
                    u.fill(0)
        allstats.append(stats)
    data={k:np.concatenate([s[k] for s in allstats]) for k in allstats[0]}
    def report(x):
        assert len(x)==N and np.isfinite(x).all()
        return [float(x.mean()),float(x.std(ddof=1)/np.sqrt(N))]
    rows=[]
    for H in Hs:
        for end in (3,6,12):
            row=dict(H=H,end=end)
            for k in vals:
                c,d=(data[H,r,end,k] for r in (1,2))
                row[k]=dict(fine=report(d),coarse=report(c),change=report(d-c),
                            vs_original=report(d-data[0,2,end,k]))
            rows.append(row)
    return dict(n=n,M=n,epsilon=eps,seed=seed,pairs=N,batch=batch,accepted=accepted,proposals=tries,
                coarse_dt=1/coarse,fine_dt=.5/coarse,rows=rows)


if __name__ == '__main__':
    import sys
    assert sys.argv[1:] in ([],['--refine'])
    refine=bool(sys.argv[1:])
    print(json.dumps([group(n,(6810 if refine else 6800)+n,coarse=32 if refine else 16)
                      for n in (2,3)],indent=2))
