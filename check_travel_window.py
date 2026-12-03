"""True nonlinear two-copy slab records; finite-dimensional checks of R98."""
import json
import numpy as np
from check_reverse import draw, stiffness


def speed(n):
    I=np.eye(n+1); D=np.diff(I,axis=0); C=I[:-1]+I[1:]
    z=np.linalg.eigvalsh(D@D.T)
    err=np.linalg.norm(C@C.T+D@D.T-4*np.eye(n))
    rows=[]
    for k in (0.,.2,.7,1.6):
        zp=4*np.sin(k/2)**2
        lam,v=np.linalg.eigh((1+zp)*I+D.T@D)
        inv=(v/np.sqrt(lam))@v.T
        unweighted=np.linalg.norm(.5*C.T@D@inv,2)
        finite=np.max(.5*np.sqrt(z*(4-z)/(1+zp+z)))
        upper=.5*(np.sqrt(5+zp)-np.sqrt(1+zp))
        err=max(err,abs(finite-unweighted),unweighted-upper)
        tilted=np.linalg.norm((.5*C.T@D+1j*.2*np.sin(k)*I)@inv,2)
        rows.append(dict(k=k,finite=float(finite),upper=float(upper),tilt_point_2=float(tilted)))
    assert err<2e-13
    return dict(n=n,rows=rows,max_error=float(err))


def ward(layers):
    I=np.eye(layers); K=I+np.diff(I,axis=0).T@np.diff(I,axis=0)
    lam,v=np.linalg.eigh(K); root=(v*np.sqrt(lam))@v.T
    J=np.block([[0*I,root],[-root,0*I]])
    d=2*layers; e=np.eye(d); gamma=np.zeros(d); gamma[[layers,-1]]=1.
    T=np.kron(J+np.diag(gamma),e)+np.kron(e,J+np.diag(gamma))
    L=np.sqrt(2)*np.outer(e[layers],e[layers]).ravel()
    R=np.sqrt(2)*np.outer(e[-1],e[-1]).ravel()
    E=np.sqrt(2)*e.ravel()/4
    face=(gamma[:,None]+gamma[None,:]).ravel()>0
    err=np.linalg.norm(T@E-(L+R)/2)+np.linalg.norm(T.T@E-(L+R)/2)
    rows=[]
    for z in (.001,.08,.9):
        mat=T+z*np.eye(d*d)
        g=.5-.25*(L-R)@np.linalg.solve(mat,L-R)
        cross=L@np.linalg.solve(mat,R)
        storage=z*(E@E-z*E@np.linalg.solve(mat,E))
        err=max(err,abs(g-cross-storage))
        diag=mat[np.ix_(face,face)]; k=mat[np.ix_(face,~face)]
        schur=mat[np.ix_(~face,~face)]+k.T@np.linalg.solve(diag,k)
        direct=L[face]@np.linalg.solve(diag,R[face])
        reduced=(k.T@np.linalg.solve(diag.T,L[face]))@np.linalg.solve(
            schur,k.T@np.linalg.solve(diag,R[face]))
        err=max(err,abs(cross-(direct-reduced)))
        rows.append(dict(z=z,net=g,cross=cross,direct_cross=direct,storage=storage))
    assert err<5e-12 and min(r['storage'] for r in rows)>0
    return dict(layers=layers,max_error=float(err),rows=rows)


def records(n,m,seed,count,batch=32,steps=24):
    # Output sites are summed, with a fixed input site by transverse translation.
    K=stiffness(n,m); eps=n**-.5; d=m*m; rng=np.random.default_rng(seed)
    chol=np.linalg.cholesky(np.linalg.inv(K)); dt=1/steps
    damp=np.exp(-dt); sig=np.sqrt(-np.expm1(-2*dt)); collected=[]; proposals=0
    stop=[n*steps*j//2 for j in (1,2,3,4)]
    def advance(q,p,h,noise):
        p-=h/2*(q@K+eps*q**3)
        q+=h/2*p
        gamma=np.exp(-h); sigma=np.sqrt(-np.expm1(-2*h)); noise=np.repeat(noise,2,axis=0)
        p[:,:d]=gamma*p[:,:d]+sigma*noise[:,:d]
        p[:,-d:]=gamma*p[:,-d:]+sigma*noise[:,-d:]
        q+=h/2*p
        p-=h/2*(q@K+eps*q**3)
    for _ in range(count//batch):
        q,p,_,tries=draw(rng,batch,chol,eps); proposals+=tries
        p[1::2,0]=rng.standard_normal(batch)
        fac=(p[::2,0]**2-p[1::2,0]**2)/2
        qc,pc=q.copy(),p.copy(); rows=[]
        def read(v):
            right=v[:,-d:]
            pair=right[::2]-right[1::2]
            c=fac*((right[::2]+right[1::2])*pair).sum(axis=1)
            return np.stack((c,pair[:,0]**2,(pair**2).mean(axis=1)),axis=1)
        for t in range(2,stop[-1]+1,2):
            a,b=rng.normal(size=(2,batch,2*d))
            advance(q,p,dt,a);advance(q,p,dt,b)
            advance(qc,pc,2*dt,(damp*a+b)/np.sqrt(1+damp*damp))
            if t in stop:
                f,c=read(p),read(pc)
                rows.append(np.stack((f,c-f),axis=-1))
        collected.append(np.stack(rows,axis=1))
    vals=np.concatenate(collected)
    return dict(n=n,M=m,epsilon=eps,count=count,seed=seed,proposals=proposals,
                dt=dt,coarse_dt=2*dt,crossing_times=[x/(steps*n) for x in stop],
                quantities=['cross_covariance','opposite_aligned_squared_momentum_difference',
                            'opposite_face_mean_squared_momentum_difference'],
                columns=['fine','coarse_minus_fine'],means=vals.mean(axis=0).tolist(),
                independent_se=(vals.std(axis=0,ddof=1)/np.sqrt(count)).tolist())


def repeated(n,m,seed,steps=16):
    # Verify a discrete version of (2449) on actual same-noise, resampled trajectories.
    rng=np.random.default_rng(seed); K=stiffness(n,m); N=len(K); d=m*m
    eps=n**-.5; dt=1/steps
    kh=K.copy()
    for _ in range(64):
        kh=K+np.diag(3*eps*np.diag(np.linalg.inv(kh)))
    q,p,_,_=draw(rng,1,np.linalg.cholesky(np.linalg.inv(K)),eps)
    p[1,0]=rng.normal()
    init=p[0]-p[1]; gamma=np.ones(N); gamma[:d]=gamma[-d:]=np.exp(-dt)
    # Columns are baseline, one insertion, two at equal sites, two at unequal sites,
    # then one column per possible earliest insertion site with full subsequent dynamics.
    qv=np.zeros((N,N+4));pv=np.zeros_like(qv);pv[:,0]=init
    def kick():
        nonlocal p,pv
        delta=eps*(q[0]**2+q[0]*q[1]+q[1]**2)-np.diag(kh-K)
        start=-dt/2*delta*qv[:,0]; same=-dt/2*delta*np.diag(qv[:,4:])
        allpair=-dt/2*delta*qv[:,4:].sum(axis=1)
        pv-=dt/2*kh@qv
        pv[:,1]+=start; pv[:,2]+=same; pv[:,3]+=allpair-same
        pv[:,4:]-=dt/2*delta[:,None]*qv[:,4:]
        pv[:,4:]+=np.diag(start)
        p-=dt/2*(q@K+eps*q**3)
    err=0.
    rows=[]
    for t in range(1,2*n*steps+1):
        kick(); q+=dt/2*p; qv+=dt/2*pv
        noise=rng.normal(size=N)*np.sqrt(1-gamma**2)
        p=p*gamma+noise;pv*=gamma[:,None]
        q+=dt/2*p; qv+=dt/2*pv; kick()
        err=max(err,np.max(abs(qv[:,:4].sum(axis=1)-(q[0]-q[1]))),
                np.max(abs(pv[:,:4].sum(axis=1)-(p[0]-p[1]))))
        if t in (steps*n,2*steps*n):
            rows.append(dict(time=t*dt,receiver_terms=pv[-d,:4].tolist(),
                             actual=float(p[0,-d]-p[1,-d])))
    assert err<2e-12 and abs(rows[-1]['receiver_terms'][2])>1e-12
    return dict(n=n,M=m,seed=seed,dt=dt,max_error=float(err),rows=rows)


def heat_capacity(n,m,eps,seed,count=8192):
    rng=np.random.default_rng(seed); K=stiffness(n,m); cov=np.linalg.inv(K)
    chol=np.linalg.cholesky(cov); N=len(K); rows=[]; proposals=0
    for _ in range(count//128):
        q,_,_,attempts=draw(rng,128,chol,eps); q=q[::2]; proposals+=attempts
        y=(q**4).sum(axis=1)
        potential=np.einsum('bi,bi->b',q@K,q)/2+eps*y/4
        rows.extend(zip(y,potential))
    y,v=np.array(rows).T
    direct=N/2+np.var(v,ddof=1)
    gap=eps*y.mean()/2-eps**2*y.var(ddof=1)/16
    residual=direct-(N-gap)
    influence=(v-v.mean())**2+eps*y/2-eps**2*(y-y.mean())**2/16
    se=influence.std(ddof=1)/np.sqrt(count)
    first=1.5*eps*np.sum(np.diag(cov)**2)
    return dict(n=n,M=m,epsilon=eps,count=count,seed=seed,proposals=proposals,
                direct_variance=direct,virial_gap=gap,first_order_gap=first,
                identity_residual=residual,paired_se=se)


if __name__=='__main__':
    print(json.dumps(dict(speeds=[speed(n) for n in (6,19,48)],
                          ward=[ward(k) for k in (3,6)],
                          repeated=[repeated(3,3,9801),repeated(5,3,9802)],
                          capacity=[heat_capacity(3,3,.05,9823),heat_capacity(5,4,.2,9825)],
                          records=[records(4,3,9804,512),records(6,4,9806,512)]),indent=2))
