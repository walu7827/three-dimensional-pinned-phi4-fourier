"""R102. Two-sign response of the deterministic three-dimensional slab with face baths."""
import json
from collections import defaultdict
import numpy as np
from check_reverse import draw, stiffness


def kernel(b):
    step={(1,0,0):1/9}
    total=defaultdict(float,step)
    for _ in range(b):
        nex=defaultdict(float)
        for (m,u,v),weight in step.items():
            for dm,du,dv,w in [(1,0,0,2),(-1,0,0,2),(0,1,0,1),(0,-1,0,1),
                               (0,0,1,1),(0,0,-1,1)]:
                if m+dm>0:
                    nex[m+dm,u+du,v+dv]+=weight*w/9
        for k,w in nex.items(): total[k]+=w
        step=nex
    return total


def edges(n,m,b,face):
    idx=np.arange((n+1)*m*m).reshape(n+1,m,m)
    mat=np.zeros((idx.size,idx.size))
    for (d,u,v),w in kernel(b).items():
        lo=0 if face else 1
        hi=n+1-d-lo
        if hi<=lo: continue
        a=np.roll(idx[lo+d:hi+d],(-u,-v),axis=(1,2)).ravel()
        c=idx[lo:hi].ravel()
        mat[a,c]+=w
    a,c=np.nonzero(mat)
    return a,c,mat[a,c],mat-mat.T


W=np.array([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])/4
def walsh(x):
    return (W@x.reshape(4,-1)).reshape(x.shape)


def ms(x):
    x=np.asarray(x)
    return [float(x.mean()),float(x.std(ddof=1)/np.sqrt(len(x)))]


def harmonic_face(n,m,t):
    """Bare slab. Map every initial momentum to the two final face-momentum rows."""
    N=n+1; d=m*m; I=np.eye(N)
    normal=I+np.diff(I,axis=0).T@np.diff(I,axis=0)
    g=np.diag(np.r_[1.,np.zeros(n-1),1.])
    trans=stiffness(1,m)[:d,:d]-2*np.eye(d)
    eig,v=np.linalg.eigh(trans); terms=np.zeros((2*d,N*d))
    for a in np.unique(np.round(eig,10)):
        k=normal+a*I
        drift=np.block([[0*I,I],[-k,-g]])
        e,V=np.linalg.eig(drift)
        assert e.real.max()<0
        pp=((V*np.exp(e*t))@np.linalg.inv(V)).real[N:,N:]
        vv=v[:,np.isclose(eig,a,rtol=0,atol=1e-8)]
        terms+=np.kron(pp[[0,-1]],vv@vv.T)
    return terms.T


def run(n,m,seed,count,eps,b=2):
    rng=np.random.default_rng(seed)
    K=stiffness(n,m); chol=np.linalg.cholesky(np.linalg.inv(K)); d=m*m
    a,c,w,S=edges(n,m,b,False); _,_,_,T=edges(n,m,b,True)
    face=np.r_[0:d,n*d:(n+1)*d]
    sign=np.r_[np.ones(d),-np.ones(d)]
    dt=1/32
    norm=1/(2*m)
    def H(q,p,mask=1):
        return 3*eps*norm*np.sum((w*mask)*(q[...,c]**2-q[...,a]**2)*p[...,a]*p[...,c],axis=-1)
    def read(q,p,H0,Hcut,H1,H2,free_cond):
        Z=walsh(p[...,face]); h=H(q,p)
        prod=(Z[1]*Z[2])@sign
        meet=(Z[0]*Z[3])@sign
        bath=(p[...,face]**2-1)@sign/2
        assert np.max(abs(walsh(bath)[3]-meet-prod))<2e-12
        free=(H1*H2)@sign
        leg1=((Z[1]-H1)*Z[2])@sign
        leg2=(H1*(Z[2]-H2))@sign
        assert np.max(abs(free+leg1+leg2-prod))<2e-12
        return np.stack([H0*h[0],2*Hcut*walsh(h)[3],H0*bath[0]/m,
                         2*Hcut*prod/m,2*Hcut*meet/m,
                         np.mean(Z[3]**2,axis=-1),2*Hcut*free/m,2*Hcut*leg1/m,
                         2*Hcut*leg2/m,free_cond,2*Hcut*(leg1+leg2)/m],axis=1)
    def step(q,p,h,xi):
        p-=h/2*(q@K+eps*q**3)
        q+=h/2*p
        p[...,face]=np.exp(-h)*p[...,face]+np.sqrt(-np.expm1(-2*h))*xi[None]
        q+=h/2*p
        p-=h/2*(q@K+eps*q**3)
    def forcecheck(q):
        Q=walsh(q)
        expr=((3*(Q[0]**2+Q[1]**2+Q[2]**2)+Q[3]**2)*Q[3]
              +6*Q[0]*Q[1]*Q[2])
        return np.max(abs(walsh(q**3)[3]-expr))
    def generatorcheck(q,p):
        F=q@K+eps*q**3
        tests=[]
        damp=np.zeros_like(p);damp[:,face]=p[:,face]
        for mat in [S,T]:
            def f(x,y): return norm*np.sum(y*((x@K+eps*x**3)@mat.T),axis=-1)
            # Complex-step directional derivative of f along the full deterministic drift.
            h=1e-19
            lf=f(q+1j*h*p,p-1j*h*(F+damp)).imag/h
            qpart=norm*np.sum(p*((p@K)@mat.T),axis=-1)
            bath=norm*np.sum(damp*(F@mat.T),axis=-1)
            ii,jj=np.nonzero(np.tril(mat,-1))
            hs=3*eps*norm*np.sum(mat[ii,jj]*(q[:,jj]**2-q[:,ii]**2)*p[:,ii]*p[:,jj],axis=-1)
            tests.append(float(np.max(abs(lf-qpart+bath-hs))))
        return max(tests)
    tallies=[]; stat=[]; err=0.; ge=0.; rejection=[0,0]
    times=[int(n*.5/dt),int(n/dt),int(n*2/dt)]
    kernels={t:harmonic_face(n,m,t*dt) for t in times}
    signed={t:np.sum(U[a]*sign*U[c],axis=1) for t,U in kernels.items()}
    for first in range(0,count,16):
        size=min(16,count-first)
        q,p,ac,tr=draw(rng,size,chol,eps)
        rejection[0]+=ac; rejection[1]+=tr
        q,p=q[::2],p[::2]; red=rng.integers(0,2,p.shape,dtype=np.int8).astype(bool)
        boundary=red[:,a]!=red[:,c]
        H0=H(q,p); Hcut=H(q,p,boundary)
        cond=np.sum((3*eps*norm*w*(q[:,c]**2-q[:,a]**2))**2,axis=-1)
        stat.append(np.stack([H0**2,cond,2*H0*Hcut],axis=1))
        ge=max(ge,generatorcheck(q,p))
        linear={t:((p*red)@U,(p*(~red))@U,
                   3*eps*norm/m*((q[:,c]**2-q[:,a]**2)@(w*signed[t]))) for t,U in kernels.items()}
        q=np.stack([q.copy() for _ in range(4)])
        p=np.stack([p,np.where(red,-p,p),np.where(red,p,-p),-p])
        assert np.max(abs(walsh(H(q,p))[3]-Hcut))<1e-12
        qc=q.copy(); pc=p.copy()
        hist=[]
        for k in range(2,times[-1]+1,2):
            x1,x2=rng.normal(size=(2,size,len(face)))
            step(q,p,dt,x1); step(q,p,dt,x2)
            xc=(np.exp(-dt)*x1+x2)/np.sqrt(1+np.exp(-2*dt))
            step(qc,pc,2*dt,xc)
            if k in times:
                err=max(err,forcecheck(q),forcecheck(qc))
                hist.append(np.stack([read(q,p,H0,Hcut,*linear[k]),read(qc,pc,H0,Hcut,*linear[k])],axis=1))
        tallies.append(np.stack(hist,axis=1))
    obs=np.concatenate(tallies); static=np.concatenate(stat)
    assert err<1e-11 and ge<1e-11
    def summarize(arr):
        delta=arr[:,0]-arr[:,1]
        return dict(fine=[ms(y) for y in arr[:,0].T],
                    coarse=[ms(y) for y in arr[:,1].T],
                    fine_minus_coarse=[ms(y) for y in delta.T],
                    paired_direct_minus_cut_autocorr=ms(arr[:,0,0]-arr[:,0,1]),
                    paired_direct_minus_sum_of_bath_channels=ms(arr[:,0,2]-arr[:,0,3]-arr[:,0,4]))
    return dict(n=n,M=m,seed=seed,count=count,epsilon=eps,truncation=b,
                edges=len(a),time_step_fine=dt,time_step_coarse=2*dt,
                proposals_accepted_including_extra=rejection[0],proposals=rejection[1],
                times=[x*dt for x in times],
                static_direct_conditional_cut=[ms(y) for y in static.T],
                independent_generator_error=ge,cubic_interference_error=float(err),
                measurements=[summarize(obs[:,i]) for i in range(len(times))])


if __name__=='__main__':
    data=dict(description='True 3D Gibbs rejection draws; independent paths by seed and slab; paired sign masks and shared noise. BAOAB, finite physical times. Entries are mean and independent-path standard error.',
              columns=['direct_HH','cut_HH','direct_H_bath_over_M','two_signals_at_face','joint_nonlinear_signal_at_face','face_mixed_velocity_square','pure_harmonic','first_signal_minus_harmonic_times_second','harmonic_first_times_second_minus_harmonic','pure_harmonic_conditioned_on_q','receiver_product_minus_harmonic'],
              runs=[run(4,3,10243,384,.5),run(6,4,10264,256,1/np.sqrt(6))])
    print(json.dumps(data,sort_keys=True,indent=2,allow_nan=False))
