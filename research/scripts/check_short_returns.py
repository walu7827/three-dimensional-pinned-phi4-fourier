"""R110. Direct Gibbs Galerkin elimination and original three-dimensional trajectory checks."""
import json
import numpy as np
from check_zero_width import gibbs_matrix
from check_reverse import stiffness, draw


def split(A, tol=2.e-10):
    u,s,_=np.linalg.svd(A,full_matrices=True)
    r=int(sum(s>tol))
    return u[:,:r],u[:,r:]


def plate(N,order):
    eps=.2
    _,_,_,basis,k,gram,raw,_,_=gibbs_matrix(order,N,eps)
    L=np.linalg.inv(np.linalg.cholesky(gram)); T=L@raw@L.T
    I=np.eye(len(T)); P=I[:,:k]; Q=I[:,k:]; Q0=Q@Q.T
    sym=(T+T.T)/2
    # Independently select tests with no face momenta from the original monomials.
    ids=[i for i,b in enumerate(basis[:k]) if all(N not in idx and 2*N-1 not in idx for _,idx in b)]
    F,_=split(np.linalg.solve(L.T,I[:,ids]))
    G,C=split(T@F)
    assert np.linalg.norm(sym@F)<1.e-9 and G.shape[1]==F.shape[1]
    # Remove only the predicted compressed kernel. Its dimension may be positive.
    _,null=split((G.T@F).T)
    H=F@null
    _,D=split(np.column_stack((G,H)))
    assert np.linalg.norm(D.T@T@H)<1.e-9 and np.linalg.norm(G.T@H)<1.e-9
    pp=np.array([(-1.)**sum(j>=N for j in b[0][1]) for b in basis])
    # Physical source is the difference of the two face kinetic energies.
    v=np.zeros(len(T)); ix=next(i for i,b in enumerate(basis) if b[0][1]==(N,N))
    v[ix]=.5; bath=np.linalg.solve(L.T,v)
    fourth=Q@np.cos(np.arange(Q.shape[1]));fourth/=np.linalg.norm(fourth)
    inputs=np.column_stack([bath,fourth]);assert np.linalg.norm(F.T@inputs)<1.e-9
    rows=[]
    for s in (1.,.03,.001):
        B=T+s*Q0
        x=np.linalg.solve(B,inputs)
        reduced=D@np.linalg.solve(D.T@B@D,D.T@inputs)
        vals=[]
        for rate in (.5,17.,300.):
            xp=np.linalg.solve(B+rate*G@G.T,inputs)
            vals.append(float(np.linalg.norm(xp-x)))
        rr=float(np.linalg.norm(Q.T@(reduced-x)))
        # Bath flux, like high input, annihilates H.
        err=float(np.linalg.norm((pp[:,None]*inputs).T@(reduced-x)))
        fail=np.linalg.solve(L.T,I[:,ids[0]]); fail/=np.linalg.norm(fail)
        xf=np.linalg.solve(B,fail); xp=np.linalg.solve(B+17*G@G.T,fail)
        control=float(np.linalg.norm(xp-xf))
        assert max(vals+[rr,err,np.linalg.norm(G.T@x)])<3.e-8 and control>1.e-3
        rows.append(dict(s=s,graph_overlap=float(np.linalg.norm(G.T@x)),finite_damping_errors=vals,
                         compressed_high_error=rr,compressed_scalar_error=err,
                         ineligible_source_change=control,bath_scalar=float(bath@x[:,0])))
    # Independent physical-width elimination for pure q and its momentum gradients.
    ids=[i for i,b in enumerate(basis) if all(max(idx)<N for _,idx in b)]
    pos,_=split(np.linalg.solve(L.T,I[:,ids]))
    V=T@pos
    ev,vec=np.linalg.eigh(V.T@V)
    pressure=[]
    for modes in sorted(set([max(1,len(ev)//2),len(ev)])):
        Fq=pos@vec[:,:modes];v=T@Fq;kk=v@np.diag(1/ev[:modes])
        _,rr=split(np.column_stack([Fq,v]));d0=rr.T@T@rr
        c=rr.T@((T-T.T)/2)@kk;e=rr.T@sym@kk
        assert np.linalg.norm(e,2)<=.5000001 and np.linalg.norm(c,2)<=np.sqrt(2)+1.e-6
        assert np.linalg.norm(bath-rr@(rr.T@bath))<1.e-10
        mm0=np.eye(len(d0))+c@c.T; rb=rr.T@bath
        for z in (0.,.04,.01,.0025):
            h=np.eye(modes)+z*kk.T@T@kk+z*z*kk.T@kk
            mm=np.eye(len(d0))-(c+e)@np.linalg.solve(h,(-c+e).T)
            true=float(bath@np.linalg.solve(T+z*I,bath))
            reduced=float(rb@np.linalg.solve(d0+z*mm,rb))
            yr=np.linalg.solve(d0+z*mm0,rb);frozen=float(rb@yr)
            th=rr.T@(pp[:,None]*rr)
            signed=float(yr@th@yr)
            stress=float(np.linalg.norm(c.T@yr)**2)
            derivative=-float(rb@np.linalg.solve(d0+z*mm0,mm0@yr))
            assert abs(derivative+signed+stress)<3.e-10
            assert abs(true-reduced)<2.e-10 and (z>0 or abs(true-frozen)<2.e-10)
            pressure.append(dict(modes=modes,z=z,exact_error=abs(true-reduced),
                                 stress_mass_error=abs(true-frozen),physical_scalar=true,
                                 signed_norm=signed,positive_stress=stress,m_derivative=derivative,
                                 face_norm=float(np.linalg.norm(e,2)),stress_norm=float(np.linalg.norm(c,2))))
    return dict(N=N,M=1,order=order,epsilon=eps,quadratic=k,total=len(T),derivative_rank=G.shape[1],
                removed_kernel=H.shape[1],rows=rows,position_gradient=pressure)


def trajectories(n,m,seed,count=512):
    K=stiffness(n,m);eps=n**-.5;N=n+1;D=m*m;V=N*D
    rng=np.random.default_rng(seed);chol=np.linalg.cholesky(np.linalg.inv(K))
    cell=np.repeat(np.arange(N),D);face=(cell==0)|(cell==n);ids=np.nonzero(face)[0]
    sig=np.sign(n/2-cell)
    W=np.stack([sig*(~face),sig*face],axis=1)
    W/=np.linalg.norm(W,axis=0)
    dt=n/192;dr=np.exp(-dt)
    rows={(scale,steps):[] for scale in (1,4) for steps in (96,192)}
    def step(q,p,h,z):
        p=p-h/2*(q@K+eps*q**3)
        q=q+h/2*p; p[:,ids]=np.exp(-h)*p[:,ids]+np.sqrt(-np.expm1(-2*h))*z
        q=q+h/2*p; p=p-h/2*(q@K+eps*q**3)
        return q,p
    def read(q,p):
        return (p*(q@K))@W,(eps*p*q**3)@W
    def kinetic(p):return .5*p**2@W
    for _ in range(count//64):
        q,p,*_=draw(rng,64,chol,eps)
        q=q[::2].copy();p=p[::2].copy()
        state=[[q.copy(),p.copy(),*read(q,p),np.zeros((64,2)),np.zeros((64,2))] for _ in range(2)]
        initial=kinetic(p)
        for j in range(4*96):
            u,v=rng.standard_normal((2,64,len(ids)))
            for ix,zz in enumerate(([(dr*u+v)/np.sqrt(1+dr**2)],[u,v])):
                h=dt*(2-ix)
                q0,p0,a,b,ha,hb=state[ix]
                for z in zz:
                    q0,p0=step(q0,p0,h,z);na,nb=read(q0,p0)
                    ha+=h/2*(a+na);hb+=h/2*(b+nb);a,b=na,nb
                state[ix]=[q0,p0,a,b,ha,hb]
                if j+1 in (96,384):
                    delta=kinetic(p0)-initial;res=delta+ha+hb
                    rows[((j+1)//96,(96,192)[ix])].append(np.column_stack((
                        res[:,0],res[:,1],(delta+ha)[:,0],(ha+hb)[:,0],delta[:,0])))
    stats=[]
    for (scale,steps),samples in rows.items():
        data=np.concatenate(samples);power=data**2;mean=np.mean(power,axis=0)
        rms=np.sqrt(mean);se=np.std(power,axis=0,ddof=1)/(2*np.sqrt(count)*rms)
        stats.append(dict(time=scale*n,steps_per_crossing=steps,rms=rms.tolist(),rms_se=se.tolist()))
    for scale in (1,4):
        a,b=[r for r in stats if r['time']==scale*n]
        assert b['rms'][0]<.8*a['rms'][0] and b['rms'][0]<.35*b['rms'][2] and b['rms'][0]<.05*b['rms'][1]
    return dict(n=n,M=m,epsilon=eps,independent_starts=count,seed=seed,
                columns=['interior_endpoint_plus_full_force','face_endpoint_plus_full_force',
                         'interior_endpoint_plus_linear_force','integrated_interior_force','interior_endpoint_change'],rows=stats)


if __name__=='__main__':
    print(json.dumps(dict(galerkin=[plate(N,o) for N in (3,4,5) for o in (80,112)],
                          microscopic=[trajectories(3,3,11033),trajectories(5,3,11053)]),indent=2))
