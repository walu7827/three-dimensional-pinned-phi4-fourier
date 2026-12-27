"""R105. Equilibrium face-velocity refresh and cubic stress in smooth delayed original bath heat."""
import json
import numpy as np
from check_reverse import draw,stiffness
from check_last_force import stats,nonlinear_stream


def w(s):
    x=np.clip(s-1.,0.,1.)
    return 30*x*x*(1-x)**2


def test_slab(n,m,count,seed):
    rng=np.random.default_rng(seed);eps=n**-.5
    K=stiffness(n,m);N=len(K);D=m*m
    chol=np.linalg.cholesky(np.linalg.inv(K))
    a=np.repeat(np.sign(n/2.-np.arange(n+1)),D)/m
    a[:D]=a[-D:]=0
    def lift(q,p):
        F=q@K+eps*q**3
        return (p*(F*q*q-2*q))@a,((p**3-3*p)*q)@a
    q,p,*_=draw(rng,4096,chol,eps);q=q[::2];p=p[::2]
    q0=q[:48];p0=p[:48]
    vl,vs=lift(q,p)
    scale=np.sqrt(np.mean((vl-vs)**2))
    z=1e-24j
    deriv=(((p0+z*(-q0@K-eps*q0**3))**2-1)*(q0+z*p0)**2)@a/2
    gen_error=float(np.max(abs(deriv.imag/z.imag-(vs-vl)[:48])))
    j=np.arange(n+1)
    a0=np.ones(n+1)/np.sqrt(n+1);a1=np.sqrt(2/(n+1))*np.cos(np.pi*(j+.5)/(n+1))
    R=np.kron(np.outer(a0,a1)-np.outer(a1,a0),np.eye(D))/np.sqrt(2*D)
    torque0=np.sum((q@K@R)*q,axis=-1);tau=np.sum((q**3@R)*q,axis=-1)
    gap=float(np.linalg.norm(K@R-R@K));ref=float(2-2*np.cos(np.pi/(n+1)))
    assert abs(gap-ref)<1e-12 and gen_error<1e-10
    fine=n/64;ds=n*np.array([.5,1.,2.,4.])
    kernels=[nonlinear_stream(n,m,eps,h) for h in (fine,2*fine)]
    data=[];signals=[];ledger=0.
    for i in range(0,count,8):
        b=min(8,count-i)
        q,p,*_=draw(rng,b,chol,eps);q=q[::2];p=p[::2]
        new=rng.normal(size=p.shape)
        face=kernels[0][1]
        pf=p.copy();pf[:,face]=new[:,face]
        # Within each replica these four paths have the same noise. Between replicas they are independent.
        qq=np.tile(q,(8,1));pp=np.tile(np.concatenate([p,pf,new,-p]),(2,1))
        co=rng.normal(size=(256,2,2,b,2*D));runs=[]
        signals.append(np.stack(lift(q,p),axis=1)/scale)
        for level,(K2,ix,step,energy) in enumerate(kernels):
            fac=level+1;h=fac*fine
            q1,p1=qq.copy(),pp.copy();H0=energy(q1,p1);Q=np.zeros(8*b);Y=np.zeros((8*b,4))
            for j in range(512//fac):
                zz=(co[j//2,j%2] if level==0 else co[j].sum(axis=0)/np.sqrt(2))
                xi=np.broadcast_to(zz[:,None],(2,4,b,2*D)).reshape(8*b,2*D)
                q1,p1,_,out=step(q1,p1,xi)
                heat=((xi*xi-out*out)/2).reshape(8*b,2,D).sum(axis=-1)
                Q+=heat.sum(axis=1)
                Y+=((heat[:,0]-heat[:,1])/(2*m))[:,None]*(w((j+.5)*h/ds)/np.sqrt(ds))
            ledger=max(ledger,float(abs(energy(q1,p1)-H0-Q).max()))
            runs.append(Y.reshape(2,4,b,4).transpose(2,0,1,3))
        data.append(np.stack(runs,axis=1))
    Y=np.concatenate(data);ss=np.concatenate(signals)
    def quantities(v):
        x=v[:,:,0];face=v[:,:,1];allp=v[:,:,2];th=v[:,:,3]
        return np.stack([.5*(x[:,0]-face[:,0])*(x[:,1]-face[:,1]),
                    .5*(x[:,0]-allp[:,0])*(x[:,1]-allp[:,1]),
                    -(x[:,0]*th[:,1]+x[:,1]*th[:,0])/2,
                    .5*(x-th).mean(axis=1)*ss[:,0],.5*(x-th).mean(axis=1)*ss[:,1],
                    .5*(x-th).mean(axis=1)*(ss[:,0]-ss[:,1])],axis=-1)
    rows=[]
    for k,d in enumerate(ds):
        A=quantities(Y[:,0,:,:,k]);B=quantities(Y[:,1,:,:,k])
        rows.append(dict(delay=d,fine=[stats(v) for v in A.T],
                         paired_fine_minus_coarse=[stats(v) for v in (A-B).T]))
    assert ledger<1e-8
    return dict(n=n,M=m,epsilon=eps,seed=seed,Gibbs_midpoints=count,static_count=4096,
                fine_step=fine,coarse_step=2*fine,energy_error=ledger,rank_one_lift_error=gen_error,
                normal_mode_gap=gap,torque_rms_harmonic=float(np.sqrt(np.mean(torque0**2))),
                nonlinear_torque_rms=float(np.sqrt(np.mean((eps*tau)**2))),
                actual_torque_rms=float(np.sqrt(np.mean((torque0+eps*tau)**2))),rows=rows)


if __name__=='__main__':
    print(json.dumps(dict(observable='Physical delayed net bath heat, support [d,2d] with unit-integral quartic taper; at each d use two conditionally independent future replicas. Heat balance relates only to unweighted records.',
             fields=['face_momentum_conditional_variance','all_momentum_conditional_variance','negative_reversal_pair',
                     'linear_velocity_readout','cubic_velocity_readout','linear_minus_cubic'],
             uncertainty='one standard error across independent midpoint/resampling tuples; static calibration uncertainty not propagated',
             slabs=[test_slab(3,3,192,10503),test_slab(5,4,192,10505)]),indent=2))
