"""Independent static samples and force identities of R101 in the nonlinear 3D slab."""
import json
import numpy as np
from check_reverse import draw,stiffness


def samples(rng,count,chol,eps):
    rows=[];trials=0
    while sum(len(v) for v in rows)<count:
        q,_,_,k=draw(rng,128,chol,eps);rows.append(q[::2]);trials+=k
    return np.concatenate(rows)[:count],trials


def angular_records(n,m,seed,A,Ks,K,count=512,batch=32):
    # Fixed, independently fitted probes from the right receiving face. The
    # motion and stationary draws use the physical onsite quartic, not Ks.
    rng=np.random.default_rng(seed);eps=n**-.5;N=len(K);D=m*m
    Gam=np.zeros(N);Gam[:D]=Gam[-D:]=1
    I=np.eye(N);Dr=np.block([[0*I,I],[-Ks,-np.diag(Gam)]])
    e,V=np.linalg.eig(Dr); S=((V*np.exp(n*e))@np.linalg.inv(V)).real
    right=S[-D:];W=right.T@right;B=W[N:,N:]; Cfit=np.linalg.inv(Ks)
    Z=W[N:,:N]@Cfit;Z=(Z-Z.T)/2; T=Z*Gam
    def om(q,p,F):
        # Contract the antisymmetric q_i p_j-q_j p_i without an N by N
        # matrix per realization. All rows are independent configurations.
        v=.75*np.sum((q**3@F)*p-((p*q*q)@F)*q,axis=1)
        AF=A@F
        return v-.5*np.sum((q@AF)*p-(p@AF)*q,axis=1)
    def probes(q,p):
        jp=3*q*q*p-p@A
        # Half p^T[J_g,Z]p = (J_gp)^T Zp for skew Z.
        cur=np.sum((jp@Z)*p,axis=1)
        return np.column_stack((cur-om(q,p,T),om(q,p,B)))
    def advance(q,p,h,noise):
        p-=h*(q@K+eps*q*q*q)/2;q+=h*p/2
        x=np.c_[p[:,:D],p[:,-D:]]
        v=np.exp(-h)*x+np.sqrt(-np.expm1(-2*h))*np.repeat(noise,2,axis=0)
        p[:,:D],p[:,-D:]=v[:,:D],v[:,D:]
        q+=h*p/2;p-=h*(q@K+eps*q*q*q)/2
    dt=.05;stops=[20*n*j for j in (1,3,6)]
    chol=np.linalg.cholesky(np.linalg.inv(K));rows=[]
    for _ in range(count//batch):
        q,p,_,_=draw(rng,batch,chol,eps);p[1::2,:D]=rng.normal(size=(batch,D))
        score=np.sum(p[::2,:D]**2-p[1::2,:D]**2,axis=1)/(2*D)
        qc,pc=q.copy(),p.copy();rr=[]
        for t in range(2,stops[-1]+1,2):
            a,b=rng.normal(size=(2,batch,2*D));g=np.exp(-dt)
            advance(q,p,dt,a);advance(q,p,dt,b)
            advance(qc,pc,2*dt,(g*a+b)/np.sqrt(1+g*g))
            if t in stops:
                def read(x,y):
                    ob=probes(x,y);f=score[:,None]*(ob[::2]-ob[1::2])
                    return np.column_stack((f,f.sum(axis=1)))
                f=read(q,p);rr.append(np.stack((f,read(qc,pc)-f),axis=-1))
        rows.append(np.stack(rr,axis=1))
    x=np.concatenate(rows)
    return dict(seed=seed,samples=count,kernel_physical_time=n,lag_over_n=[1,3,6],
                dt_fine=dt,dt_coarse=2*dt,probes=['Xi','Omega','sum'],
                columns=['fine','coarse_minus_fine'],means=x.mean(axis=0).tolist(),
                independent_se=(x.std(axis=0,ddof=1)/np.sqrt(count)).tolist())


def check(n,m,seed):
    K=stiffness(n,m);N=len(K);eps=n**-.5
    ch=np.linalg.cholesky(np.linalg.inv(K));rng=np.random.default_rng(seed)
    q,tr=samples(rng,12288,ch,eps)
    # Fit static covariance and cubic regression on the first split. Average
    # exact normal reflection and transverse translations before inversion.
    def equiv(A):
        grid=np.arange(N).reshape(n+1,m,m);out=0*A
        for x in range(m):
            for y in range(m):
                idx=np.roll(grid,(x,y),axis=(1,2))
                for t in (idx,idx[::-1]):
                    idx1=t.ravel();out+=A[np.ix_(idx1,idx1)]
        return out/(2*m*m)
    C=equiv(q.T@q/len(q))
    fit=equiv((q**3).T@q/len(q))@np.linalg.inv(C)
    A=(fit+fit.T)/2
    Ks=K+eps*A
    # Held out covariance checks; the paper uses exact Gibbs coefficients.
    h,tr2=samples(rng,6144,ch,eps)
    g=h**3-h@A
    a=0;b=m*m
    test=np.column_stack((g[:,a]*h[:,a],g[:,a]*h[:,b],
                          (h@Ks)[:,a]*h[:,a]-1,(h@Ks)[:,a]*h[:,b]))
    means=test.mean(axis=0);se=test.std(axis=0,ddof=1)/np.sqrt(len(test))
    S=rng.normal(size=(N,N))/N;S=(S+S.T)/2
    Z=rng.normal(size=(N,N))/N;Z=(Z-Z.T)/2
    Gam=np.zeros(N);Gam[:m*m]=1;Gam[-m*m:]=1
    T=Z*Gam
    err=0.;conditional=0.;example=None
    def pot(x,B):return (x**3)@B@x/4-x@A@B@x/2
    def om(x,p,B):
        ang=np.outer(x,p)-np.outer(p,x)
        return np.sum((.75*x[:,None]**2*B-.5*A@B)*ang)
    for i in range(18):
        x=h[i];p=rng.normal(size=N)
        force=K@x+eps*x**3
        gg=x**3-A@x; J=3*np.diag(x*x)-A
        JZ=J@Z-Z@J
        def Y(x,p):return (x**3-A@x)@Z@p+pot(x,T)
        z=1j*1e-16
        ydot=Y(x+z*p,p-z*(force+Gam*p)).imag/z.imag
        xi=.5*p@JZ@p-om(x,p,T)
        for B in (S,T):
            udot=pot(x+z*p,B).imag/z.imag
            err=max(err,abs(gg@B@p-udot-om(x,p,B)))
        err=max(err,abs(gg@Z@Ks@x-xi+ydot))
        lam,U=np.linalg.eigh(J);u=U.T@p
        diag=np.diag(U.T@JZ@U)
        conditional=max(conditional,np.max(abs(diag)),abs((u*u)@diag/2))
        if example is None:
            example=dict(force_position=float(gg@Z@Ks@x),curvature=float(.5*p@JZ@p),
                         boundary=float(-om(x,p,T)),total_derivative=float(ydot))
    assert err<1e-11 and conditional<1e-11
    # Check the mixed and positive Gram square sums on disjoint windows.
    I=np.eye(N);zero=0*I;Cuse=np.linalg.inv(Ks)
    Drift=np.block([[zero,I],[-Ks,-np.diag(Gam)]])
    ev,V=np.linalg.eig(Drift)
    assert ev.real.max()<0
    iv=np.linalg.inv(V)
    Uright=np.eye(2*N)[:,-m*m:]
    E=V.conj().T@Uright;pair=ev.conj()[:,None]+ev
    base=(E@E.conj().T)/pair
    lags=np.r_[0,np.geomspace(.01,80,29)]
    square_tot=0.;mixed_tot=0.;acc=0*np.real(base);neg=0.
    for l,r in zip(lags,lags[1:]):
        gram=(iv.conj().T@(base*np.exp(pair*l)*np.expm1(pair*(r-l)))@iv).real
        neg=min(neg,float(np.linalg.eigvalsh((gram+gram.T)/2)[0]))
        square_tot+=np.linalg.norm(gram)**2
        mixed=gram[N:,:N]@Cuse
        mixed_tot+=np.linalg.norm((mixed-mixed.T)/2)**2
        acc+=gram
    cap=np.block([[Ks,zero],[zero,I]])/2
    slack=float(np.linalg.eigvalsh(cap-acc)[0])
    assert neg>-1e-9 and slack>-1e-9 and square_tot <=np.linalg.norm(cap,2)*np.trace(cap)+1e-8
    return dict(n=n,M=m,epsilon=eps,seed=seed,training=len(q),independent_holdout=len(h),
                proposal_counts=[tr,tr2],regression='finite-sample symmetric fit; not exact Gibbs moments',
                holdout_columns=['cubic_on_same_q','cubic_on_next_q','force_on_same_q_minus_one','force_on_next_q'],
                holdout_means=means.tolist(),holdout_se=se.tolist(),
                exact_pathwise_identity_error=float(err),curvature_basis_diagonal_error=float(conditional),
                individual_nonzero_terms=example,gram_disjoint_squared_sum=square_tot,
                mixed_skew_squared_sum=mixed_tot,gram_smallest_eigenvalue=neg,gram_cap_slack=slack,
                true_time_records=angular_records(n,m,seed+100,A,Ks,K))


if __name__=='__main__':
    print(json.dumps([check(3,3,10133),check(5,4,10154)],indent=2))
