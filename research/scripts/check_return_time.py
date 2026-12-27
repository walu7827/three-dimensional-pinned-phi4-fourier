"""R107. True slab work, its two-contact coefficient, and exact lag splitting."""
import json
import numpy as np
from check_reverse import draw
from check_interior_heat import reference
from check_last_force import nonlinear_stream, stats


def window(t):
    u=(t-1)*(2-t)
    return np.exp(4-1/np.maximum(u,1e-6))


def test(n,m,count,seed):
    eps=n**-.5
    K,Kh,c,A,C,err=reference(n,m,eps)
    V=len(K); D=m*m; ix=np.r_[0:D,n*D:V]; I=np.eye(2*V)
    chol=np.linalg.cholesky(np.linalg.inv(K)); rng=np.random.default_rng(seed)
    ds=n*np.array([1.,2.,4.]); fine=n/96; lag=n
    models=[]
    for h in (fine,2*fine):
        _,_,step,E=nonlinear_stream(n,m,eps,h)
        U=np.linalg.inv(I-h*A/2);R=2*U-I
        models.append((h,step,E,U,R,np.linalg.matrix_power(R,round(lag/h))))
    vals=[]; acceptance=[0,0];ledger=0.;dcheck=0.
    for i in range(0,count,16):
        b=min(16,count-i)
        q,p,na,nt=draw(rng,b,chol,eps);acceptance[0]+=na;acceptance[1]+=nt
        raw=rng.normal(size=(384,2,2*b,2*D))
        inputs=np.concatenate((q,p),axis=1);level=[]
        for ii,(h,step,energy,U,R,RL) in enumerate(models):
            x=inputs.copy();z=x.copy();y=0*x
            l=round(lag/h);buf=np.zeros((l+1,*y.shape))
            mass=np.zeros((len(x),len(ds),4));bath=np.zeros(len(x))
            for j in range(round(8*n/h)):
                xi=raw[j//2,j%2] if ii==0 else raw[j].sum(axis=0)/np.sqrt(2)
                zn=z@R.T+np.sqrt(2*h)*(xi@U[:,V+ix].T)
                q1,p1,phi,out=step(x[:,:V],x[:,V:],xi)
                xn=np.concatenate((q1,p1),axis=1);bath+=((xi*xi-out*out)/2).sum(axis=1)
                xm=(x+xn)/2;zm=(z+zn)/2
                u=zm[:,:V];dq=zn[:,:V]-z[:,:V]
                F=(u*u+dq*dq/4-3*c)*u;P=zm@C[:,V:]
                yn=y@R.T-h*eps*(F@U[:,V:].T)
                yo=buf[(j-l)%(l+1)]@RL.T if j>=l else 0*y
                yno=buf[(j+1-l)%(l+1)]@RL.T if j+1>=l else 0*y
                def deriv(y,yn):
                    v=(yn+y)/2
                    df=(3*u*u+dq*dq/4-3*c)*v[:,:V]+u*dq*(yn[:,:V]-y[:,:V])/2
                    return (df*P+F*(v@C[:,V:])).sum(axis=1)
                val=np.stack((((phi-3*c*xm[:,:V])*(xm@C[:,V:])).sum(axis=1),
                             (F*P).sum(axis=1),deriv(y,yn),deriv(yo,yno)),axis=1)
                if i==0 and j in (0,l,2*l):
                    delta=1e-22j
                    zz=zm+delta*(yn+y)/2;dd=dq+delta*(yn[:,:V]-y[:,:V])
                    ff=(zz[:,:V]**2+dd*dd/4-3*c)*zz[:,:V]
                    dcheck=max(dcheck,float(np.max(abs((ff*(zz@C[:,V:])).sum(axis=1).imag/delta.imag-val[:,2]))))
                    # Differentiate the interpolated nonlinear time-step residual too.
                    res=(yn-y)-h*((yn+y)/2@A.T)
                    res[:,V:]+=h*eps*F
                    dcheck=max(dcheck,float(np.max(abs(res))))
                mass+=(-2*eps*h/m)*val[:,None,:]*(window((j+.5)*h/ds)/np.sqrt(ds))[None,:,None]
                buf[(j+1)%(l+1)]=yn;x,z,y=xn,zn,yn
            ledger=max(ledger,float(np.max(abs(energy(x[:,:V],x[:,V:])-energy(inputs[:,:V],inputs[:,V:])-bath))))
            v=mass.reshape(b,2,len(ds),4)
            diff=v[:,:,:,0]-v[:,:,:,1];err2=diff-v[:,:,:,2];old=v[:,:,:,3]
            def pair(u):return u[:,0]*u[:,1]
            level.append(np.stack((pair(diff),pair(err2),pair(diff)-pair(err2),
                        (diff**2-err2**2).mean(axis=1),pair(old),
                        (old**2).mean(axis=1),(v[:,:,:,2]**2).mean(axis=1)),axis=-1))
        vals.append(np.stack(level,axis=1))
    a=np.concatenate(vals)
    assert ledger<1e-8 and dcheck<1e-10
    return dict(n=n,M=m,epsilon=eps,seed=seed,independent_states=count,acceptance=acceptance,
                fine_step=fine,coarse_step=2*fine,min_lag=lag,first_law_defect=ledger,
                tangent_defect=dcheck,rows=[dict(d=d,fine=[stats(x) for x in a[:,0,j].T],
                fine_minus_coarse=[stats(x) for x in (a[:,0,j]-a[:,1,j]).T]) for j,d in enumerate(ds)])


def shell(m,seed,size):
    rng=np.random.default_rng(seed)
    k=rng.integers(0,m,(size,3,2))
    k=np.concatenate((k,((k[:,0]+k[:,1]-k[:,2])%m)[:,None,:]),axis=1)
    axial=rng.integers(0,2,(size,4)); mass2=1+.5/np.sqrt(m)
    omega=np.sqrt(mass2+4*axial+4*np.sum(np.sin(np.pi*k/m)**2,axis=2))
    two=abs(omega[:,0]+omega[:,1]-omega[:,2]-omega[:,3])
    gap=(omega.sum(axis=1)[:,None]-2*omega).min(axis=1)
    return dict(M=m,seed=seed,samples=size,reference_mass_squared=mass2,
                smallest_one_against_three=float(gap.min()),
                two_against_two=[dict(width=h,fraction_and_se=stats((two<=h).astype(float))) for h in (.1,.03,.01)],
                exact_to_roundoff=int((two<1e-13).sum()))


if __name__=='__main__':
    print(json.dumps(dict(fields=['conditional_squared_error_one_contact','conditional_squared_error_two_contacts',
            'conditional_error_decrease','path_squared_error_decrease','old_tangent_conditional_norm_squared',
            'old_tangent_path_norm_squared','total_tangent_path_norm_squared'],
            errors='one SE across independent original Gibbs states; two independent futures per state, coupled across models and steps',
            original=[test(3,3,192,10703),test(5,3,192,10705)],
            auxiliary=[shell(m,10700+m,200000) for m in (16,31,64)]),indent=2))
