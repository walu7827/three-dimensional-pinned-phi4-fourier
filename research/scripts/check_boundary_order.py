"""R96. Exact discrete boundary algebra and coupled BAOAB on nonlinear 3D slabs."""
import json
import numpy as np
from check_reverse import stiffness, draw


def algebra(seed):
    rng = np.random.default_rng(seed)
    # Mirrored pairs of entrance states. A path piece has constant reward d_ij,
    # travel time h_ij and symmetric probability k_ij; reversing exchanges i,j.
    n = 8
    flip = np.arange(n) ^ 1
    def sym(a):
        a = .5*(a+a.T)
        return .5*(a+a[np.ix_(flip, flip)])
    def transition():
        a = sym(rng.uniform(.1, 1., (n, n)))
        np.fill_diagonal(a, 0)
        a *= .9/np.max(a.sum(1))
        np.fill_diagonal(a, 1-a.sum(1))
        return a
    k, u = transition(), transition()
    h = sym(rng.uniform(.2, 1.8, (n, n)))
    d = rng.normal(size=(n, n))
    d = .5*(d+d.T)
    d -= d[np.ix_(flip, flip)].copy()
    hbar = np.sum(k*h)/n
    rows = []
    for z in (.001, .3, 2.):
        e = np.exp(-z*h)
        a = -np.expm1(-z*h)/z
        c, b = k*e, np.sum(k*a*d, axis=1)
        kill = np.sum(k*d*d*(h-a))/(n*hbar*z)
        def read(t):
            # Independent first-flight equation at each entrance, then mean over
            # the initial point of a length-biased segment.
            v = np.linalg.solve(np.eye(n)-c@t, b)
            return np.sum(k*(d*d*(h-a)/z + d*a*(t@v)[None,:]))/(n*hbar)
        lo, actual, hi = map(read, (np.eye(n)[flip], u, np.eye(n)))
        gap = 2*b@np.linalg.solve(np.eye(n)-c@c, b)/(n*hbar)
        assert lo-1e-12 <= actual <= hi+1e-12 and abs(hi-lo-gap) < 1e-11
        assert abs(read(.5*(np.eye(n)[flip]+np.eye(n)))-kill) < 1e-11
        rows.append(dict(z=z, lower=lo, actual=actual, killed=kill, upper=hi,
                         width_error=abs(hi-lo-gap), commutator=float(np.linalg.norm(c@u-u@c))))
    return rows


def killed_identity(seed):
    rng = np.random.default_rng(seed)
    n = 12
    th = np.eye(n)[np.arange(n)^1]
    mirror = np.eye(n)[np.arange(n)^2]
    rates = rng.uniform(.1, 1., (n,n))
    rates = .5*(rates+th@rates.T@th)
    rates = .5*(rates+mirror@rates@mirror)
    # Diagonal killing balances the escape sum without spoiling reversal.
    # A common additional rate ensures that every row actually loses mass.
    np.fill_diagonal(rates, 0.)
    k = np.max(rates.sum(axis=1))*np.eye(n)-rates+.001*np.eye(n)
    b = rng.normal(size=n)
    b = (b+th@b)/2
    b = b-mirror@b
    p,q = rng.normal(size=(2,n))
    assert np.max(abs(k.T-th@k@th)) < 1e-13
    assert np.min(k@np.ones(n)) > 0
    rows = []
    for s in (1., .01, 1e-8):
        a = s*np.eye(n)+k
        d,f = b-a@p,b-a@q
        direct = b@np.linalg.solve(a,b)/n
        via = (b@q+(th@p)@f+(th@d)@np.linalg.solve(a,f))/n
        false = (b@q+p@f+d@np.linalg.solve(a,f))/n
        assert abs(via-direct)<1e-12 and abs(false-direct)>1e-4
        rows.append(dict(s=s,error=abs(via-direct),without_reversal=abs(false-direct)))
    return rows


def stats(a):
    return [float(a.mean()), float(a.std(ddof=1)/np.sqrt(len(a)))]


def slab(n, m, r, seed, count=768, batch=96):
    rng = np.random.default_rng(seed)
    k = stiffness(n,m)
    chol = np.linalg.cholesky(np.linalg.inv(k))
    eps = n**-.5
    z = 1.
    face = np.r_[0:m*m, len(k)-m*m:len(k)]
    w = np.repeat([1.,-1.],m*m)/(2*m)
    rows = []
    num_hit = np.zeros(2, dtype=int)
    last_phys = 0.
    for _ in range(count//batch):
        initial, vel = [], []
        while sum(map(len, initial)) < batch:
            q,p,_,_ = draw(rng,batch,chol,eps)
            q,p = q[::2],p[::2]
            ok = abs(q).max(axis=1)<r
            initial.append(q[ok])
            vel.append(p[ok])
        q0,p0 = np.concatenate(initial)[:batch],np.concatenate(vel)[:batch]
        b = rng.gamma(2.,1/z,size=batch)
        def state():
            return dict(q=q0.copy(),p=p0.copy(),s=np.zeros(batch),total=np.zeros(batch),
                        alt=np.zeros(batch),piece=np.zeros(batch),squares=np.zeros(batch),
                        hits=np.zeros(batch,dtype=int))
        states = [[state(),state()] for _ in range(2)]
        def drift(y, h, reflecting):
            q,p = y['q'],y['p']
            # Integrates the constant momentum heat only during the A substep.
            obs = (p[:,face]**2)@w
            rem = np.full(batch,h)
            vv = np.where(p==0,1.,p)
            if not reflecting:
                ta,tb = (-r-q)/vv,(r-q)/vv
                lo = np.maximum(0,np.max(np.where(p==0,-np.inf,np.minimum(ta,tb)),axis=1))
                hi = np.minimum(h,np.min(np.where(p==0,np.inf,np.maximum(ta,tb)),axis=1))
                dx = np.where(np.any((p==0)&(abs(q)>=r),axis=1),0.,np.maximum(0,hi-lo))
                ds = np.minimum(dx,np.maximum(0,b-y['s']))
                y['s'] += ds
                y['total'] += ds*obs
                q += h*p
                return
            while np.any(rem>0):
                wall = np.min(np.where(p!=0,(np.where(p>0,r,-r)-q)/np.where(p==0,1.,p),np.inf),axis=1)
                seg = np.minimum(rem,np.maximum(wall,0.))
                hit = (wall<=rem)&(rem>0)
                ds = np.minimum(seg,np.maximum(0,b-y['s']))
                val = ds*obs
                y['total'] += val
                y['alt'] += np.where(y['hits']%2,-val,val)
                y['piece'] += val
                y['s'] += ds
                q += seg[:,None]*p
                np.clip(q,-r,r,out=q)
                active = hit & (y['s'] < b)
                y['squares'][active] += y['piece'][active]**2
                y['piece'][active] = 0.
                y['hits'][active] += 1
                p[hit] *= -1
                rem -= seg
        def step(y,h,noise,reflecting):
            q,p = y['q'],y['p']
            p -= .5*h*(q@k+eps*q*q*q)
            drift(y,.5*h,reflecting)
            p[:,face] = np.exp(-h)*p[:,face]+np.sqrt(-np.expm1(-2*h))*noise
            drift(y,.5*h,reflecting)
            p -= .5*h*(q@k+eps*q*q*q)
        dt = 1/32
        t=0.
        while any(np.any(y['s']<b-1e-12) for pair in states for y in pair):
            g1,g2 = rng.normal(size=(2,batch,len(face)))
            c = np.exp(-dt)
            coarse = (c*g1+g2)/np.sqrt(1+c*c)
            for j, path in enumerate(([coarse],[g1,g2])):
                for g in path:
                    for which,y in enumerate(states[j]):
                        if np.any(y['s']<b-1e-12):
                            step(y,2*dt/len(path),g,which==1)
            t += 2*dt
            assert t < 256
        last_phys = max(last_phys,t)
        est=[]
        for j,(auth,ref) in enumerate(states):
            num_hit[j] += ref['hits'].sum()
            est.append(np.array([ref['alt']**2,auth['total']**2,
                                 ref['squares']+ref['piece']**2,ref['total']**2])/(2*b))
        rows.append(est)
    x = np.concatenate(rows,axis=2)
    def values(x):
        lo,a,k,h = x
        return {name:stats(v) for name,v in zip(
            ('lower','actual_trace','first_exit','upper','upper_minus_lower',
             'actual_minus_lower','upper_minus_actual'),(lo,a,k,h,h-lo,a-lo,h-a))}
    return dict(n=n,M=m,epsilon=eps,seed=seed,r=r,z=z,records=count,
                dt=[1/16,1/32],canonical_exits=num_hit.tolist(),max_physical_time=last_phys,
                estimates=[values(v) for v in x],paired_step_change=values(x[1]-x[0]))


if __name__=='__main__':
    print(json.dumps(dict(chain=algebra(9601),killed=killed_identity(9607),slabs=[slab(2,2,.92,9611),slab(3,3,1.12,9623)],
                          sampling='mean and independent-record standard error'),indent=2))
