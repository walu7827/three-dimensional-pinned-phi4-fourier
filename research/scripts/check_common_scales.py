"""R100. Time Fourier convention exp(-i omega t), in crossing-time units."""
import json
import numpy as np
from check_reverse import draw, stiffness


def matched_kernel():
    # Tilt the positive v-ray to damp oscillations. The Mellin moments use
    # an independent real-axis mesh; the t-domain comparison is made below.
    dy=.02
    y=dy*np.arange(-900,901)
    c=np.exp(np.pi**2/8)/np.sqrt(2*np.pi)
    g=lambda u: c*np.exp(-u*u/2)*np.cos(np.pi*u/2)
    mg=[float(np.sum(np.exp(j*y)*g(y))*dy) for j in (0,1,3,5)]
    assert abs(mg[0]-1)<1e-13 and max(abs(v) for v in mg[1:])<1e-9,mg
    dtlog=.003
    yl=dtlog*np.arange(-5500,4001)
    x=np.exp(yl)
    yv=y+1j*np.pi/4
    v=np.exp(yv)
    kernel=np.concatenate([-(xx*xx)*np.imag(np.exp(1j*xx[:,None]*v)@(dy*v*v*g(yv)))
                           for xx in np.array_split(x,32)])
    mass=float(np.sum(kernel)*dtlog)
    first=float(np.sum(kernel*yl)*dtlog)
    assert abs(mass)<1e-10 and abs(first-np.pi/2)<1e-9,(mass,first)
    tails={str(h):float(dtlog*np.sum(np.abs(kernel[abs(yl)>h]))) for h in (2,3,4,5)}
    return dtlog,yl,kernel,dict(mellin_moments=mg,log_mass=mass,
            first_log_moment=first,absolute_tails=tails)


def harmonic(n, shift):
    # Whitened harmonic Gibbs coordinates, ordered quadratic Wick tensors.
    N = n+1
    eye = np.eye(N)
    ev, Q = np.linalg.eigh((1+shift)*eye+np.diff(eye,axis=0).T@np.diff(eye,axis=0))
    A = (Q*np.sqrt(ev))@Q.T
    gamma = np.zeros(N)
    gamma[[0,-1]] = 1
    one = np.block([[0*eye,A],[-A,np.diag(gamma)]])
    d = 2*N
    I = np.eye(d)
    K = n*(np.kron(one,I)+np.kron(I,one))
    x = np.sqrt(K.diagonal())  # isometric realization of the face gradient
    T = np.kron(np.r_[np.ones(N),-np.ones(N)],np.r_[np.ones(N),-np.ones(N)])
    L,R = [np.sqrt(2*n)*np.outer(I[j],I[j]).ravel() for j in (N,d-1)]
    B = (L-R)/2
    h = np.divide(B,x,out=np.zeros_like(B),where=x!=0)
    E = np.sqrt(2)*I.ravel()/(4*np.sqrt(n))
    assert np.linalg.norm(K@E-(L+R)/2)<1e-12
    eig,W = np.linalg.eig(one)
    H = np.kron(W,W)
    Hi = np.kron(np.linalg.inv(W),np.linalg.inv(W))
    rates = (n*(eig[:,None]+eig)).ravel()
    def res(z,f): return H@((Hi@f)/(rates+z))
    def D(z): return h-x*res(z,B)
    def U(z): return 2*D(z)-h
    rng=np.random.default_rng(10031+n)
    p=res(.07,B).real+.012*rng.normal(size=len(B))
    w=K@p-B
    zz=(.07+1.3j,.21-.89j)
    err={}
    err['mixed_scattering']=abs(h@h-np.vdot(U(zz[0]),U(zz[1]))-
                                2*(zz[0].conjugate()+zz[1])*np.vdot(res(zz[0],B),res(zz[1],B)))
    err['complex_residual']=np.linalg.norm(D(zz[0])-(h-x*p)-x*res(zz[0],w+zz[0]*p))
    # Independent integrated dissipation from all pairs of modes.
    coeff=Hi@p
    gram=(H.conj().T@(x[:,None]**2*H))/(rates.conj()[:,None]+rates)
    err['plancherel']=abs(np.vdot(coeff,gram@coeff)-p@p/2)
    a,q=.017,.73
    v,wt=np.polynomial.legendre.leggauss(96)
    def integrate(func,lo,hi):
        return (hi-lo)/2*np.tensordot(wt,np.stack([func(t) for t in (hi+lo)/2+v*(hi-lo)/2]),axes=1)
    phases=[]
    iref=.08*rng.normal(size=len(B)); jref=.12*rng.normal(size=len(B))
    Zi=B-K@iref; Zj=B-K@jref
    for ang in (np.pi/4,np.pi/2):
        ray=integrate(lambda y:D(np.exp(y+1j*ang)).imag,np.log(a),np.log(q))
        arc=integrate(lambda v:(D(q*np.exp(1j*v))-D(a*np.exp(1j*v))).real,0,ang)
        err['angle_'+str(ang)]=np.linalg.norm(arc-ray)
        phases.append(dict(angle=float(ang),phase_integral=float(h@ray),arc=float(h@arc)))
    z=.21*np.exp(.25j*np.pi)
    exact=B@res(z,B)-(T*Zi)@res(z,Zj)
    expanded=(B@jref+(T*iref)@Zj-z*B@res(z,jref)-z*(T*iref)@res(z,B)
              +z*(T*iref)@jref-z**2*(T*iref)@res(z,jref))
    err['two_source_complex']=abs(exact-expanded)
    # Invert the two-source identity in physical time, using the integrated
    # tensor semigroup for each term independently at two different times.
    for t in (.59,7.1):
        int1=-np.expm1(-rates*t)/rates
        int2=(np.expm1(-rates*t)+rates*t)/rates**2
        lhs=B@(H@(int2*(Hi@B)))-(T*Zi)@(H@(int2*(Hi@Zj)))
        rhs=(t*(B@jref+(T*iref)@Zj)-B@(H@(int1*(Hi@(iref+jref))))+
             (T*iref)@(H@((-np.expm1(-rates*t))*(Hi@jref))))
        err['time_endpoints_'+str(t)]=abs(lhs-rhs)
    zz=1j*.39
    err['cross_storage']=abs(h@D(zz)-R@res(zz,L)-zz*(E@E-zz*E@res(zz,E)))
    err['single_source_phase']=np.linalg.norm((x*res(zz,Zi)-x*res(zz,B)).imag-
                                               zz.imag*(x*res(zz,iref)).real)
    jump=D(0).real-(h-x*p)
    err['dc_energy']=abs((h-2*x*p)@jump+jump@jump+p@w)
    # Cross transform on the real frequency axis versus integrated physical
    # cross heat on the tilted numerical kernel, using a separate time mesh.
    dtlog,yl,ker,kinfo=matched_kernel()
    coef=(R@H)*(Hi@L)
    yf=.002*np.arange(-8000,8001)
    gf=np.exp(np.pi**2/8-yf*yf/2)*np.cos(np.pi*yf/2)/np.sqrt(2*np.pi)
    comparisons=[]
    for r in (.17,.8,2.):
        A=.002*gf@np.imag((1/(rates[None,:]+1j*r*np.exp(yf)[:,None]))@coef)
        t=np.exp(yl)/r
        Wt=(((np.expm1(-t[:,None]*rates)+t[:,None]*rates)/(rates*rates))@coef).real/t
        Wcenter=(((np.expm1(-rates/r)+rates/r)/(rates*rates))@coef).real*r
        alt=-dtlog*ker@(Wt-Wcenter)
        err['matched_window_'+str(r)]=abs(A-alt)
        comparisons.append(dict(r=r,frequency=A,heat=alt))
    assert max(err.values())<5e-11,err
    return dict(n=n,transverse_shift=shift,errors=err,phase_integrals=phases,matched=comparisons,kernel=kinfo)


def nonlinear(n,m,seed,count=768,batch=32,steps=24):
    """Two estimators of the same compactly windowed sine transform (no DC fit)."""
    assert count%batch==0 and steps%2==0
    rng=np.random.default_rng(seed)
    K=stiffness(n,m); eps=n**-.5; d=m*m
    chol=np.linalg.cholesky(np.linalg.inv(K))
    T=4.; freqs=np.array([.7,2.])
    dt=1/steps; damp=np.exp(-dt); Tsteps=int(T*n*steps)
    # An additional compact time window uses the signed log-Gaussian average
    # of (2499). Precompute its derivatives on the same observation mesh.
    r_match=.8
    vv=.025*np.arange(-640,641)+1j*np.pi/4
    vi=np.exp(vv)
    gg=.025*np.exp(np.pi**2/8-vv**2/2)*np.cos(np.pi*vv/2)/np.sqrt(2*np.pi)
    ts=np.arange(0,Tsteps+1,2)*dt/n
    phi=np.exp(1j*(r_match*ts[:,None])*vi)@np.stack((gg,1j*vi*gg,-vi**2*gg),axis=1)
    def masks(index):
        t=ts[index]
        u=t/T
        a=16*u*u*(1-u)**2
        b=32*u*(1-u)*(1-2*u)/T
        c=32*(1-6*u+6*u*u)/T**2
        s=np.sin(freqs*t); co=np.cos(freqs*t)
        u0,u1,u2=phi[index].imag
        return (np.r_[a*s,a*u0],
                np.r_[(c-freqs**2*a)*s+2*b*freqs*co,c*u0+2*b*r_match*u1+a*r_match**2*u2])
    recorded_masks=[masks(i) for i in range(len(ts))]
    def advance(q,p,heat,h,noise):
        p-=.5*h*(q@K+eps*q*q*q); q+=.5*h*p
        before=np.stack((p[:,:d],p[:,-d:]),axis=1)
        after=np.exp(-h)*before+np.sqrt(-np.expm1(-2*h))*np.repeat(noise,2,axis=0)
        heat+=(after**2-before**2).sum(axis=2)/(2*m*np.sqrt(n))
        p[:,:d],p[:,-d:]=after[:,0,:],after[:,1,:]
        q+=.5*h*p; p-=.5*h*(q@K+eps*q*q*q)
    def read(p,H,fac):
        right=p[:,-d:]
        c=n*fac*np.sum((right[::2]-right[1::2])*(right[::2]+right[1::2]),axis=1)
        f=-.5*np.prod(H,axis=1).reshape(-1,2).mean(axis=1)
        return c,f
    rows=[]; proposals=0
    for _ in range(count//batch):
        q,p,_,tries=draw(rng,batch,chol,eps); proposals+=tries
        p[1::2,0]=rng.normal(size=batch)
        fac=(p[::2,0]**2-p[1::2,0]**2)/2
        qc,pc=q.copy(),p.copy()
        H=np.zeros((2*batch,2)); Hc=H.copy()
        integrals=np.zeros((batch,2,len(freqs)+1,2))
        for i in range(2,Tsteps+1,2):
            a,b=rng.normal(size=(2,batch,2,d))
            advance(q,p,H,dt,a);advance(q,p,H,dt,b)
            advance(qc,pc,Hc,2*dt,(damp*a+b)/np.sqrt(1+damp*damp))
            kt,kt2=recorded_masks[i//2]
            mesh=2*dt/n*(.5 if i==Tsteps else 1.)
            for j,(mom,heat) in enumerate(((p,H),(pc,Hc))):
                c,f=read(mom,heat,fac)
                integrals[:,j,:,0]+=mesh*c[:,None]*kt
                integrals[:,j,:,1]+=mesh*f[:,None]*kt2
        rows.append(integrals)
    data=np.concatenate(rows)
    data=np.concatenate((data,(data[...,0]-data[...,1])[...,None]),axis=-1)
    def stats(x):return dict(mean=x.mean(axis=0).tolist(),se=(x.std(axis=0,ddof=1)/np.sqrt(count)).tolist())
    return dict(n=n,M=m,seed=seed,count=count,epsilon=eps,proposals=proposals,
                T=T,sine_frequencies=freqs.tolist(),third_window_log_gaussian_center=r_match,physical_dt=dt,coarse_dt=2*dt,
                columns=['window_times_cross_covariance','window_second_derivative_times_heat_product','paired_difference'],
                fine=stats(data[:,0]),coarse_minus_fine=stats(data[:,1]-data[:,0]))


if __name__=='__main__':
    print(json.dumps(dict(harmonic=[harmonic(3,0.),harmonic(5,1.8)],
                          nonlinear=[nonlinear(3,3,10003),nonlinear(5,4,10005)]),indent=2))
