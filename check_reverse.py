"""Original nonlinear slab, short paired records only. OPENBLAS_NUM_THREADS=1.

Independent equilibrium pairs. Within a pair, use two independent noises
from a common exact rejection draw. Couple coarse/fine OU kicks exactly.
These finite time and size diagnostics do not estimate the limiting DC.
"""
import json
import numpy as np


def stiffness(n, m):
    d = m*m
    diff = np.diff(np.eye(n+1),axis=0)
    shift = np.roll(np.eye(m),1,axis=0)
    L = 2*np.eye(m)-shift-shift.T
    return (np.kron(np.eye(n+1)+diff.T@diff,np.eye(d))+
            np.kron(np.eye(n+1),np.kron(L,np.eye(m))+np.kron(np.eye(m),L)))


def draw(rng, count, chol, eps):
    accepted, tried, total = [], 0, 0
    while total < count:
        x = rng.standard_normal((count,len(chol)))@chol.T
        ok = np.log(rng.random(count)) < -eps*np.sum(x**4,axis=1)/4
        accepted.append(x[ok])
        tried += count
        total += int(ok.sum())
    q = np.concatenate(accepted)[:count]
    p = rng.standard_normal(q.shape)
    return np.repeat(q,2,axis=0),np.repeat(p,2,axis=0),total,tried


def measure(n,m,seed,count=4096,R=3,steps=32,across=False):
    rng=np.random.default_rng(seed)
    K=stiffness(n,m)
    eps=1/np.sqrt(n)
    M2=m*m
    chol=np.linalg.cholesky(np.linalg.inv(K))
    sign=np.repeat([1.,-1.],M2)
    scale=m*np.sqrt(2*n*R)
    assert steps%2==0 and count%128==0
    dt=1/steps
    fine=np.exp(-dt)
    # Three adjacent windows, all of length R in crossing units.
    def advance(state,xi,h,w):
        q,p,heat,obs=state
        damp=np.exp(-h)
        p -= h/2*(q@K+eps*q*q*q)
        q += h/2*p
        before=np.concatenate((p[:,:M2],p[:,-M2:]),axis=1)
        after=damp*before+np.sqrt(-np.expm1(-2*h))*xi
        p[:,:M2],p[:,-M2:]=after[:,:M2],after[:,M2:]
        heat[:,w] += (after**2-before**2)@sign/(4*scale)
        if across:
            obs[:,3+w] += np.sum(after[:,M2:]**2-before[:,M2:]**2,axis=1)/(2*scale)
        if w==0:
            if across:
                obs[:,6] += (np.sum(before[:,M2:]*xi[:,M2:],axis=1)/np.linalg.norm(before[:,M2:],axis=1)*np.sqrt(h/(n*R)))
                obs[:,2] += (np.sum(before[:,:M2]*xi[:,:M2],axis=1)/
                             np.linalg.norm(before[:,:M2],axis=1)*np.sqrt(h/(n*R)))
            obs[:,0] += h*(before**2+after**2)@sign/(4*scale)
            obs[:,1] += (np.sum(before*sign*xi,axis=1)/np.linalg.norm(before,axis=1)
                         *np.sqrt(h/(n*R)))
        q += h/2*p
        p -= h/2*(q@K+eps*q*q*q)

    def stats(state):
        _,_,heat,obs=state
        q=heat[:,0]
        e,z=obs[:,:2].T
        m0=q+e
        def pair(x):
            return x.reshape(-1,2).mean(axis=1)
        def diff(x):
            return x[::2]-x[1::2]
        out=dict(q2=pair(q*q),e2=pair(e*e),qe=pair(q*e),m2=pair(m0*m0),
                 z2=pair(z*z),mz_error2=pair((np.sqrt(2)*m0-z)**2),
                 z_hermite4=pair(z**4-6*z*z+3),
                 shared_start_q=q[::2]*q[1::2],shared_start_e=e[::2]*e[1::2])
        if across:
            signals={}
            zl=obs[:,2]
            for i,name in [(1,'adjacent'),(2,'delayed')]:
                right=obs[:,3+i]  # positive into the slab
                # Sign covariance equals positive conditional mean for centered heat.
                signals[name+'_right_sign']=pair(np.sqrt(np.pi/2)*np.sign(zl)*right)
                signals[name+'_right_linear']=pair(zl*right)
                signals[name+'_both_sign']=pair(-np.sqrt(np.pi/2)*np.sign(zl)*heat[:,i])
                signals[name+'_storage_difference']=pair(np.sqrt(np.pi/2)*np.sign(zl)*(right+heat[:,i]))
                signals[name+'_mirror']=pair(np.sqrt(np.pi/8)*(np.sign(zl)-np.sign(obs[:,6]))*right)
                stored=obs[:,7+i]-obs[:,6+i]
                drift=right+heat[:,i]-stored
                signals[name+'_stored']=pair(np.sqrt(np.pi/2)*np.sign(zl)*stored)
                signals[name+'_energy_error']=pair(np.sqrt(np.pi/2)*np.sign(zl)*drift)
                signals[name+'_energy_error2']=pair(drift**2)
                signals[name+'_right_mean']=pair(right)
            signals['left_sign_mean']=pair(np.sign(zl))
            return signals
        for i,label in [(1,'adjacent'),(2,'delayed')]:
            y=heat[:,i]
            # Each would give G_ell-G at the asymptotic cutoffs.
            lin=-diff(z)*diff(y)/(2*np.sqrt(2))
            sg=-np.sqrt(np.pi)*diff(np.sign(z))*diff(y)/4
            raw=-np.sqrt(np.pi)*diff(np.sign(m0))*diff(y)/4
            h3=diff((z**3-3*z)/np.sqrt(6))*diff(y)/2
            for k,v in dict(linear=lin,sign=sg,raw_sign=raw,
                            sign_minus_linear=sg-lin,third=h3).items():
                out[label+'_'+k]=v
        return out

    batches=[[],[]]
    acc=tries=0
    for _ in range(count//128):
        q,p,a,b=draw(rng,128,chol,eps)
        acc+=a
        tries+=b
        states=[(q.copy(),p.copy(),np.zeros((256,3)),np.zeros((256,10 if across else 2))) for _ in range(2)]
        for w in range(3):
            for _ in range((steps//2)*n*R):
                x,y=rng.standard_normal((2,256,2*M2))
                advance(states[0],x,dt,w)
                advance(states[0],y,dt,w)
                advance(states[1],(fine*x+y)/np.sqrt(1+fine**2),2*dt,w)
            if across:
                for q,p,_,obs in states:
                    obs[:,7+w]=np.sum(.5*(p*p+q*(q@K))+.25*eps*q**4,axis=1)/(2*scale)
        for bag,state in zip(batches,states):
            bag.append(stats(state))
    def summary(v):
        return dict(mean=v.mean(),se=v.std(ddof=1)/np.sqrt(len(v)))
    result={}
    for k in batches[0][0]:
        f,c=[np.concatenate([b[k] for b in group]) for group in batches]
        assert len(f)==count and np.all(np.isfinite(f+c))
        result[k]=dict(fine=summary(f),coarse=summary(c),paired_change=summary(f-c))
    return dict(n=n,M=m,epsilon=eps,R=R,seed=seed,independent_pairs=count,
                dt_fine=dt,dt_coarse=2*dt,accepted=acc,proposals=tries,results=result)


if __name__=='__main__':
    import sys
    if sys.argv[1:]==['--across']:
        data=[measure(n,n,6710+n,steps=64,across=True) for n in (2,3)]
    elif sys.argv[1:]==['--refine']:
        data=[measure(n,n,6710+n,steps=64) for n in (2,3)]
    elif not sys.argv[1:]:
        data=[measure(2,2,6702),measure(3,3,6703)]
    else:
        raise SystemExit('optional flag --refine or --across')
    print(json.dumps(data,indent=2,sort_keys=True))
