"""R106, original Langevin slab and same-state Hartree comparisons. Only NumPy needed."""
import json, math
import numpy as np
from check_reverse import stiffness,draw
from check_last_force import nonlinear_stream,stats
from check_slow_bath import w


def reference(n,m,eps):
    K=stiffness(n,m);N=len(K);D=m*m
    c=np.diag(np.linalg.inv(K)).copy()
    for j in range(250):
        Kh=K+3*eps*np.diag(c);v=np.diag(np.linalg.inv(Kh))
        if max(abs(v-c))<2e-14:break
        c=(v+c)/2
    else:raise ValueError('Hartree iteration')
    damp=np.zeros(N);damp[:D]=damp[-D:]=1
    sign=np.zeros(N);sign[:D]=1;sign[-D:]=-1
    A=np.block([[np.zeros_like(K),np.eye(N)],[-Kh,-np.diag(damp)]])
    H=np.diag(np.r_[np.zeros(N),sign/2])
    I=np.eye(2*N);h=.25
    U=np.linalg.inv(I-h*A/2);R=2*U-I;C=-h*U.T@H@U
    for j in range(70):
        if np.linalg.norm(R,ord=np.inf)<1e-13:break
        C=C+R.T@C@R;R=R@R
    else:raise ValueError('Lyapunov tail')
    C=(C+C.T)/2
    err=np.max(abs(A.T@C+C@A-H))
    assert err<1e-10
    return K,Kh,c,A,C,float(err)


def born(n,m,eps,Q,A,C,rng,qs,dirs,ds,dt):
    # Independent Gaussian directions contract the symmetric tensors without tracing
    # a gigantic fourth-order array. Face directions were zeroed before entry.
    N=qs.shape[1];b=len(qs);I=np.eye(2*N)
    R=2*np.linalg.inv(I-dt*A/2)-I
    x=np.zeros((5,b,2*N));x[0,:,:N]=qs;x[1:,:,N:]=dirs
    mass=np.zeros((b,len(ds),2))
    for j in range(round(2*max(ds)/dt)):
        xx=x@R.T;mid=(xx+x)/2
        a=mid[:,:,:N];v=mid@C[:,N:]
        cubic=v[0]*a[1]*a[2]*a[3]+a[0]*sum(v[k]*a[1+(k%3)]*a[1+((k+1)%3)] for k in (1,2,3))
        quartic=sum(v[k]*np.prod(a[[z for z in (1,2,3,4) if z!=k]],axis=0) for k in (1,2,3,4))/4
        val=(-2*eps/m)*np.stack((cubic.sum(axis=-1),quartic.sum(axis=-1)),axis=-1)
        mass+=val[:,None,:]*(dt*w((j+.5)*dt/ds)/np.sqrt(ds))[None,:,None];x=xx
    return mass*mass*np.array([6.,24.])


def run(n,m,seed,count):
    eps=n**-.5;D=m*m;rng=np.random.default_rng(seed);K,Kh,c,A,C,err=reference(n,m,eps)
    N=len(K);chol=np.linalg.cholesky(np.linalg.inv(K));T=n*np.array([.5,1.,2.]);dt=n/64
    ix=np.r_[0:D,n*D:N];I=np.eye(2*N)
    q,_,*_=draw(rng,512,chol,eps);q=q[::2]
    dirs=rng.normal(size=(4,len(q),N));dirs[:,:,ix]=0
    ba=born(n,m,eps,None,A,C,rng,q,dirs,T,dt);bb=born(n,m,eps,None,A,C,rng,q,dirs,T,2*dt)
    rhos=np.array([1.,-1.,2**-.5,-2**-.5,.5,-.5,0.])
    kernels=[nonlinear_stream(n,m,eps,h) for h in (dt,2*dt)]
    allv=[];ledger=0.;refcheck=0.
    for i in range(0,count,4):
        B=min(4,count-i);q,p,*_=draw(rng,B,chol,eps);q=q[::2];p=p[::2]
        z=rng.normal(size=p.shape);face=rng.normal(size=(B,len(ix)))
        copies=[p]
        for r in rhos:
            v=r*p+np.sqrt(max(0,1-r*r))*z;v[:,ix]=face;copies.append(v)
        p0=np.concatenate(copies);q0=np.tile(q,(len(copies),1))
        noise=rng.normal(size=(128,2,2,B,2*D));vlevels=[]
        for level,(K2,ix2,step,energy) in enumerate(kernels):
            fac=level+1;h=fac*dt;midmat=np.linalg.inv(I-h*A/2);RR=2*midmat-I
            x=np.concatenate((q0,p0),axis=1);xh=x.copy()
            val=np.zeros((len(x),len(T),4));bath=np.zeros(len(x));E=energy(q0,p0)
            for j in range(256//fac):
                zz=(noise[j//2,j%2] if level==0 else noise[j].sum(axis=0)/np.sqrt(2))
                xi=np.concatenate((zz[0],np.tile(zz[1],(len(rhos),1))))
                nxt=xh@RR.T+np.sqrt(2*h)*(xi@midmat[:,N+ix].T)
                q1,p1,force,out=step(x[:,:N],x[:,N:],xi)
                xn=np.concatenate((q1,p1),axis=1);xm=(xn+x)/2;xhm=(nxt+xh)/2
                hbath=((xi*xi-out*out)/2).reshape(len(x),2,D).sum(axis=2)
                heat=(hbath[:,0]-hbath[:,1])/2;bath+=hbath.sum(axis=1)
                wh=-2*eps*np.sum((xm@C[:,N:])*(force-3*c*xm[:,:N]),axis=1)*h
                wh0=-2*eps*np.sum((xhm@C[:,N:])*(xhm[:,:N]**3-3*c*xhm[:,:N]),axis=1)*h
                # Discrete calorimeter using a one-step harmonic twin from the ACTUAL state.
                shadow=x@RR.T+np.sqrt(2*h)*(xi@midmat[:,N+ix].T)
                ps=(shadow[:,N+ix]+x[:,N+ix])/2
                shb=((np.sqrt(2*h)*xi-h*ps)*ps).reshape(len(x),2,D).sum(axis=2)
                corrected=heat-(shb[:,0]-shb[:,1])/2+np.sum(((xn-shadow)@C)*(xn+shadow),axis=1)
                val+=np.stack((heat,wh,wh0,corrected),axis=1)[:,None,:]*(w((j+.5)*h/T)/(m*np.sqrt(T)))[None,:,None]
                refcheck=max(refcheck,float(np.max(abs(heat-((np.sqrt(2*h)*xi-h*xm[:,N+ix])*xm[:,N+ix]).reshape(len(x),2,D).sum(axis=2)@np.array([.5,-.5])))))
                xh=nxt;x=xn
            ledger=max(ledger,float(np.max(abs(energy(x[:,:N],x[:,N:])-E-bath))))
            vlevels.append(val.reshape(len(copies),B,len(T),4).transpose(1,0,2,3))
        allv.append(np.stack(vlevels,axis=1))
    assert ledger<1e-8 and refcheck<1e-9
    raw=np.concatenate(allv)
    def read(v):
        heat,nonlin,first,tw=v.T
        def bands(x):
            cov=x[0]*x[1:]
            e1=(cov[0]+cov[1])/2;o1=(cov[0]-cov[1])/2
            e2=(cov[2]+cov[3])/2;o2=(cov[2]-cov[3])/np.sqrt(2)
            o3=cov[4]-cov[5]
            return [e1-cov[6]-2*(e2-cov[6]),o1-3*o2+2*o3,-cov[1]]
        return np.array(bands(nonlin)+bands(nonlin-first)+[bands(heat)[2],(tw[0]-nonlin[0])**2]).T
    rows=[]
    for k,d in enumerate(T):
        a=read(raw[:,0,:,k,:]);b=read(raw[:,1,:,k,:])
        rows.append(dict(d=float(d),force_measurements=[stats(x) for x in a.T],
                         coarse_fine_differences=[stats(x) for x in (a-b).T],
                         first_insertion_ranks_3_4=[stats(x) for x in ba[:,k,:].T],
                         first_insertion_step_differences=[stats(x) for x in (ba-bb)[:,k,:].T]))
    return dict(n=n,M=m,epsilon=eps,seed=seed,replicas=count,independent_tensor_samples=512,
                fine_step=dt,coarse_step=2*dt,lyapunov_defect=err,first_law_defect=ledger,
                measured_bath_increment_defect=refcheck,rows=rows)


if __name__=='__main__':
    print(json.dumps(dict(fields=['even_rank_at_least_4_filtered','odd_rank_at_least_5_filtered','negative_reversal',
               'even_rank_at_least_4_after_second_contact_filtered','odd_rank_at_least_5_after_second_contact_filtered',
               'negative_reversal_after_second_contact','negative_reversal_raw_heat','one_step_calorimeter_minus_work_mse'],
             uncertainty='sample mean and one standard error over independent Gibbs tuples; within-tuple noise and step comparisons coupled',
             slabs=[run(3,3,10603,192),run(5,3,10605,192)]),indent=2))
