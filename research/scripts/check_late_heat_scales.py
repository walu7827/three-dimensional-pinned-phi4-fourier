"""R99 delayed heat. Units of time in reported tables are n physical units."""
import json
import numpy as np
from check_reverse import stiffness, draw

PHI=(1+np.sqrt(5.))/2


def summary(x):
    return dict(mean=np.mean(x,axis=0).tolist(),se=(np.std(x,axis=0,ddof=1)/np.sqrt(len(x))).tolist())


def budget():
    # Verify counting exponents symbolically as (k exponent, log k exponent).
    mul=lambda *v:tuple(map(sum,zip(*v)))
    layers=(1,0); duration=(1,0); d=(1,0); ltime=(1,1); insertions=(8,2)
    costs=[mul(layers,(7,0),duration),mul(layers,(8,0)),
           mul(layers,insertions,d,ltime)]
    assert max(costs)==(11,3)
    # k=L^(1/11)/log L has k^11 (log k)^3 / L = O((log L)^-8).
    return dict(coarse_exponents=costs,limiting_log_L_power=-11+3,
                omitted_vs_log_penalty_logk_gap=2)


def harmonic(n,transverse=0.):
    N=n+1; I=np.eye(N); diff=np.diff(I,axis=0); K=(1+transverse)*I+diff.T@diff
    gamma=np.zeros(N);gamma[[0,-1]]=1
    drift=np.block([[0*I,I],[-K,-np.diag(gamma)]])
    eig,vec=np.linalg.eig(drift); b=vec[-1,:]*np.linalg.inv(vec)[:,N]
    rates=n*(eig[:,None]+eig[None,:]).ravel()
    coeff=2*n*np.outer(b,b).ravel()
    def moment(t,i):
        tt=np.array(t)
        q=tt[...,None]*rates
        if i==0: a=np.exp(q)
        elif i==1: a=np.expm1(q)/rates
        else: a=(np.expm1(q)-q)/rates**2
        return np.real(a@coeff)
    a=.42; J=5; d=a*PHI**np.arange(J+3); W=moment(d,2)/d
    x,v=np.polynomial.legendre.leggauss(112); x=(1+x)/2; v=v/2
    rows=[]; errors=[]
    for j in range(J):
        w=PHI*d[j]; delay=d[j]
        # Area under the rectangular input and output. F'' is the actual harmonic cross kernel.
        c=w*w/d[j]*float(v@moment(delay+w*x[:,None]+w*x[None,:],0)@v)
        direct=PHI**3*W[j+3]-2*PHI**2*W[j+2]+W[j]
        rows.append(c); errors.append(abs(c-direct))
    H=PHI**3*W[2:]-W[1:-1]-W[:-2]
    errors.append(abs(sum(rows)-(H[-1]-H[0])))
    t=np.geomspace(1.,1e7,109)
    weights=np.zeros_like(t)
    for j in range(-6,50):
        y=t/PHI**j
        weights+=np.maximum(0.,np.minimum(y-1,PHI**3-y))
    errors.append(np.max(abs(weights-np.sqrt(5))))
    # Uniform endpoint average: exact (2474) also holds with a uniform dilation.
    aa,bb=.2,2.; left,right=.11,.19
    s=left*x[:,None]+right*x[None,:]
    def avg(t):return (moment(2*t+s,2)-moment(t+s,2))/t
    edge=avg(bb)-avg(aa)
    # Integrate endpoint slopes obtained by direct integration of the cross kernel.
    q=np.array([np.sum(vv*(moment(z*bb+s,1)-moment(z*aa+s,1)))
                for z,vv in zip(1+x,v)])
    errors.append(abs(np.sum(edge)-q.sum())/edge.size)
    shape=np.sqrt(v[:,None]*v[None,:])*edge
    singular=np.linalg.svd(shape,compute_uv=False)
    assert max(errors)<3e-11
    return dict(n=n,transverse=transverse,a=a,delayed_terms=rows,max_check_error=float(max(errors)),
                waveform_singular_values=singular[:4].tolist())


def scalar_identity():
    n=3; N=n+1; I=np.eye(N); diff=np.diff(I,axis=0)
    lam,V=np.linalg.eigh(I+diff.T@diff); root=(V*np.sqrt(lam))@V.T
    gamma=np.zeros(N); gamma[[0,-1]]=1
    one=np.block([[0*I,root],[-root,np.diag(gamma)]])
    Id=np.eye(2*N); K=n*(np.kron(one,Id)+np.kron(Id,one))
    theta=np.kron(np.r_[np.ones(N),-np.ones(N)],np.r_[np.ones(N),-np.ones(N)])
    B=np.sqrt(n/2)*(np.outer(Id[N],Id[N])-np.outer(Id[-1],Id[-1])).ravel()
    p=np.linalg.solve(K+.09*np.eye(len(K)),B)+.01*np.sin(np.arange(len(K)))
    w=K@p-B
    # Matrix Taylor at a small step and exact doubling.
    t=2.1; y=-K*t/256; I=np.eye(len(K)); P=I.copy(); term=I.copy()
    for j in range(1,22):term=term@y/j;P+=term
    for _ in range(8):P=P@P
    avg=np.linalg.solve(K,I-P)/t
    tri=np.linalg.solve(K,I-avg)
    lhs=B@p-B@tri@B
    rhs=(theta*p)@(I-P)@p/t-(theta*w)@avg@p+(theta*p)@(I-avg)@w-(theta*w)@tri@w
    assert abs(lhs-rhs)<1e-12
    return dict(width=t,scalar_lhs=lhs,scalar_rhs=rhs,abs_error=abs(lhs-rhs))


def state_pass(n,t):
    N=n+1; I=np.eye(N); diff=np.diff(I,axis=0)
    lam,V=np.linalg.eigh(I+diff.T@diff); root=(V*np.sqrt(lam))@V.T
    gamma=np.zeros(N); gamma[[0,-1]]=1
    one=np.block([[0*I,root],[-root,np.diag(gamma)]])
    e=np.eye(2*N); K=n*(np.kron(one,e)+np.kron(e,one))
    theta=np.kron(np.r_[np.ones(N),-np.ones(N)],np.r_[np.ones(N),-np.ones(N)])
    B=np.stack([np.sqrt(2*n)*np.outer(e[i],e[i]).ravel() for i in (N,2*N-1)],axis=1)
    eig,U=np.linalg.eig(one)
    def propagate(s):
        p=np.real((U*np.exp(-n*s*eig))@np.linalg.inv(U))
        return np.kron(p,p)
    I=np.eye(len(K)); P=propagate(t); A=np.linalg.solve(K,P-P@P)/t
    S=theta[:,None]*A; err=np.linalg.norm(S-S.T)
    v=-np.linalg.solve(K,(I-P)@B)/np.sqrt(t)
    ev,V=np.linalg.eigh((S+S.T)/2); cols=V.T@v; defect=1-ev*ev
    assert np.min(defect)>0
    z=cols/np.sqrt(defect[:,None]); signal=v[:,0]@S@v[:,1]
    err=max(err,abs(signal-np.sum(z[:,0]*z[:,1]*ev*defect)))
    l,V0=np.linalg.eigh(I-A.T@A)
    inv=(V0/np.sqrt(l))@V0.T
    defect_ratio=np.linalg.eigvalsh(inv@(I-P@P.T)@inv).max()
    # Independent causal read from the two actual Langevin source tensors.
    x,w=np.polynomial.legendre.leggauss(48)
    def second(s):
        return float(B[:,0]@np.linalg.solve(K,np.linalg.solve(K,(propagate(s)-I+s*K)@B[:,1])))
    direct=sum(q*(second((u+2)*t)-2*second((u+1)*t)+second(u*t))/t
               for u,q in zip(1.5+x/2,w/2))
    err=max(err,abs(direct-signal))
    assert err<3e-10 and defect_ratio<100.
    return dict(n=n,t=t,signal=signal,max_error=float(err),relative_defect=defect_ratio,
                column_norms=np.linalg.norm(z,axis=0).tolist(),
                repeated_odd=[float(np.sum(cols[:,0]*cols[:,1]*ev**(2*m+1))) for m in (1,4,16)])


def microscopic(n,m,seed,count=768,base=.5,J=4,dtc=.1,batch=48):
    rng=np.random.default_rng(seed); K=stiffness(n,m); eps=1/np.sqrt(n)
    cov=np.linalg.inv(K); chol=np.linalg.cholesky(cov); D=m*m
    scales=base*PHI**np.arange(J+3); samples=[]; proposals=0
    def advance(state,h,noise):
        q,p,heat=state
        p-=h/2*(q@K+eps*q*q*q);q+=h*p/2
        pf=np.concatenate((p[:,:D],p[:,-D:]),axis=1)
        out=np.exp(-h)*pf+np.sqrt(-np.expm1(-2*h))*noise
        heat+=(.5/(m*np.sqrt(n))*(out-pf)*(out+pf)).reshape(len(p),2,D).sum(axis=2)
        p[:,:D],p[:,-D:]=out[:,:D],out[:,-D:]
        q+=h*p/2;p-=h/2*(q@K+eps*q*q*q)
    def read(logs):
        h=np.stack(logs,axis=1)
        w=-h[:,:,0]*h[:,:,1]/(2*scales)
        cross=-.5*(h[:,1:J+1,0]*(h[:,3:J+3,1]-h[:,2:J+2,1])+
                   h[:,1:J+1,1]*(h[:,3:J+3,0]-h[:,2:J+2,0]))/scales[:J]
        pred=PHI**3*w[:,3:J+3]-2*PHI**2*w[:,2:J+2]+w[:,:J]
        return np.column_stack((cross,cross-pred,(cross-pred).sum(axis=1)/np.sqrt(5)))
    for _ in range(count//batch):
        q,p,_,tr=draw(rng,batch,chol,eps);proposals+=tr
        fine=[q[::2].copy(),p[::2].copy(),np.zeros((batch,2))]
        coarse=[x.copy() for x in fine]
        lf=[];lc=[];prev=0.
        for r in scales:
            interval=n*(r-prev);steps=int(np.ceil(interval/dtc));h=interval/steps/2
            for _ in range(steps):
                x,y=rng.normal(size=(2,batch,2*D))
                advance(fine,h,x);advance(fine,h,y)
                g=np.exp(-h);advance(coarse,2*h,(g*x+y)/np.sqrt(1+g*g))
            lf.append(fine[2].copy());lc.append(coarse[2].copy());prev=r
        f=read(lf);c=read(lc)
        samples.append(np.stack((f,c-f),axis=-1))
    results=np.concatenate(samples)
    return dict(n=n,M=m,epsilon=eps,seed=seed,independent_paths=len(results),proposals=proposals,
                upper_dt_coarse=dtc,upper_dt_fine=dtc/2,crossing_times=scales.tolist(),
                fields=['four delayed covariances','four same-sample identity residuals',
                        'summed identity residual over sqrt(5)'],columns=['fine','coarse_minus_fine'],
                stats=summary(results))


if __name__=='__main__':
    print(json.dumps(dict(budget=budget(),scalar=scalar_identity(),
                    harmonic=[harmonic(3),harmonic(5,1.4)],
                    state_pass=[state_pass(3,t) for t in (.25,1.3,2.4)],
                    microscopic=[microscopic(3,3,9903),microscopic(5,4,9905)]),indent=2))
