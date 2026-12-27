"""R103. Actual nonlinear 3D slabs, common input noises, exact discrete energy ledger."""
import json
import numpy as np
from check_reverse import draw, stiffness


def stats(v):
    v=np.asarray(v)
    return [float(v.mean()),float(v.std(ddof=1)/np.sqrt(len(v)))]


def nonlinear_stream(n,m,eps,h):
    K=stiffness(n,m); v=len(K); ix=np.r_[0:m*m,n*m*m:v]
    damp=np.zeros(v); damp[ix]=1
    inv=np.linalg.inv(2*np.eye(v)+np.diag(h*damp)+h*h*K/2)
    def energy(q,p):return ((p*p+q*(q@K)).sum(axis=-1)/2+eps*(q**4).sum(axis=-1)/4)
    def step(q,p,xi):
        rhs=2*p-h*(q@K);rhs[:,ix]+=np.sqrt(2*h)*xi
        u=(rhs-h*eps*q**3)@inv
        for _ in range(10):
            d=h*u
            force=((d/4+q)*d+1.5*q*q)*d+q**3
            new=(rhs-h*eps*force)@inv
            if np.max(abs(new-u))<5e-14:
                u=new;break
            u=new
        else:raise ValueError('discrete gradient did not converge')
        qp=q+h*u;pp=2*u-p
        out=xi-np.sqrt(2*h)*u[:,ix]
        return qp,pp,force,out
    return K,ix,step,energy


def operators(n,m,tau,N,kappa,b,choose=None):
    # Odd N avoids the Nyquist singularity of the exact midpoint time symbol.
    h=tau/N; om=np.fft.fftfreq(N)*2*np.pi
    v=2*np.tan(om/2)/h; end=1+1j*np.tan(om/2)
    faces=[0,n]; E=np.eye(n+1)[:,faces]; G=E@E.T; I=np.eye(n+1)
    allops=[]; ge=un=pe=0.
    for ix in range(m):
        for iy in range(m):
            if choose is not None and (ix,iy)!=choose: continue
            a=7-2*np.cos(2*np.pi*ix/m)-2*np.cos(2*np.pi*iy/m)
            K=np.diag(np.full(n+1,a))-np.diag(np.ones(n),1)-np.diag(np.ones(n),-1)-G
            A=K-v[:,None,None]**2*I+1j*v[:,None,None]*G
            C=np.linalg.inv(A)[:,faces,:]
            S=np.eye(2)-2j*v[:,None,None]*C[:,:,faces]
            un=max(un,np.max(abs(S.conj().transpose(0,2,1)@S-np.eye(2))))
            keep=np.minimum(abs(abs(v)-np.sqrt(a-2)),abs(abs(v)-np.sqrt(a+2)))>kappa**2
            yy=a-v[keep]**2
            z=np.empty(len(yy),complex); inside=abs(yy)<2
            z[inside]=np.exp(-1j*np.sign(v[keep][inside])*np.arccos(yy[inside]/2))
            z[~inside]=2/(yy[~inside]+np.sign(yy[~inside])*np.sqrt(yy[~inside]**2-4))
            dp=1/z-1+1j*v[keep];r=-(z-1+1j*v[keep])/dp;lam=r*r*z**(2*n)
            js=np.arange(n+1)
            left=(z[:,None]**js+r[:,None]*z[:,None]**(2*n-js))/dp[:,None]
            C0=np.stack((left,left[:,::-1]),axis=1)
            ge=max(ge,np.max(abs(C0/(1-lam[:,None,None])-C[keep])))
            D=np.zeros_like(C);D[keep]=C0*sum(lam**j for j in range(b))[:,None,None]
            w=np.zeros(N,complex);w[keep]=1-lam**b
            Sb=w[:,None,None]*np.eye(2)-2j*v[:,None,None]*D[:,:,faces]
            F=np.sqrt(2)*1j*v[:,None,None]*D
            J=np.sqrt(2)*end[:,None,None]*np.concatenate((1j*v[:,None,None]*D,-D@K),axis=-1)
            bases=[]
            for side in range(2):
                u,s,_=np.linalg.svd(J[:,side,:],full_matrices=False)
                Q=u[:,s>max(s)*1e-12]
                pe=max(pe,np.max(abs(J[:,side,:]-Q@(Q.conj().T@J[:,side,:]))))
                bases.append(Q)
            allops.append((w,Sb,F,J,bases))
    return allops,[float(ge),float(un),float(pe)]


def measure_block(n,m,eps,tau,ops,xi,out,force,before,after):
    B,N=xi.shape[:2];norm=4*m*np.sqrt(tau);sg=np.array([1.,-1.])
    def xform(x):
        x=x.reshape(B,N,-1,m,m)
        return np.fft.fftn(x,axes=(1,3,4),norm='ortho').transpose(0,3,4,1,2).reshape(B,m*m,N,-1)
    def xend(x):
        return np.fft.fftn(x.reshape(B,-1,m,m),axes=(2,3),norm='ortho').transpose(0,2,3,1).reshape(B,m*m,-1)
    def squared(x): return (np.sum(abs(x)**2,axis=1)@sg)/norm
    def read(X,Y,F,dp,dq):
        XX=xform(X);YY=xform(Y);FF=xform(F)*np.sqrt(tau/N)
        U=np.concatenate((xend(dp),xend(dq)),axis=-1)/np.sqrt(tau)
        o=np.zeros(B);nl=np.zeros(B);fr=np.zeros(B);err=0.
        for k,(w,Sb,FM,J,bases) in enumerate(ops):
            target=w[None,:,None]*YY[:,k]
            incident=np.einsum('tij,btj->bti',Sb,XX[:,k])
            nonlinear=eps*np.einsum('tij,btj->bti',FM,FF[:,k])
            end=np.einsum('tij,bj->bti',J,U[:,k])
            err=max(err,np.max(abs(target-incident-nonlinear-end)))
            for a,Q in enumerate(bases):
                for Z in [target,incident,nonlinear]:
                    Z[:,:,a]-=(Z[:,:,a]@Q.conj())@Q.T
            err=max(err,np.max(abs(target-incident-nonlinear)))
            o+=squared(target);fr+=squared(incident)
            nl+=(2*np.real(np.sum(incident.conj()*nonlinear,axis=1))@sg)/norm+squared(nonlinear)
        err=max(err,np.max(abs(o-fr-nl)))
        return o,nl,fr,float(err)
    dq=after[0]-before[0];dp=after[1]-before[1]
    out_energy,np_,fp,e1=read(xi,out,force,dp,dq)
    in_energy,nm,fm,e2=read(out[:,::-1],xi[:,::-1],force[:,::-1],dp,-dq)
    net=((np.sum(xi**2-out**2,axis=1).reshape(B,2,m*m).sum(axis=-1))@sg)/norm
    return np.stack([net,in_energy-out_energy,nm,np_,fm,fp],axis=-1),max(e1,e2)


def slab(n,m,tau,coarse,seed,count,kappa=.25,b=3):
    eps=n**-.5; rng=np.random.default_rng(seed);h=tau/coarse
    Ns=[coarse*3,coarse]; kernels=[nonlinear_stream(n,m,eps,tau/N) for N in Ns]
    models=[operators(n,m,tau,N,kappa,b) for N in Ns]
    chol=np.linalg.cholesky(np.linalg.inv(kernels[0][0]))
    results=[];ledger=ident=0.
    for start in range(0,count,8):
        batch=min(8,count-start)
        q,p,_,_=draw(rng,batch,chol,eps);q=q[::2];p=p[::2]
        qp=[(q.copy(),p.copy()),(q.copy(),p.copy())];blocks=[]
        for j in range(3):
            X=rng.normal(size=(batch,Ns[0],2*m*m))
            XX=[X,X.reshape(batch,coarse,3,-1).sum(axis=2)/np.sqrt(3)]
            part=[]
            for l,N in enumerate(Ns):
                K,face,step,energy=kernels[l];q,p=qp[l];before=(q.copy(),p.copy())
                outs=[];forces=[]
                for k in range(N):
                    q,p,f,y=step(q,p,XX[l][:,k]);outs.append(y);forces.append(f)
                outs=np.stack(outs,axis=1);forces=np.stack(forces,axis=1)
                delta=energy(q,p)-energy(*before)
                ledger=max(ledger,np.max(abs(delta-np.sum(XX[l]**2-outs**2,axis=(1,2))/2)))
                qp[l]=(q,p)
                obs,e=measure_block(n,m,eps,tau,models[l][0],XX[l],outs,forces,before,qp[l])
                ident=max(ident,e);part.append(obs)
            blocks.append(np.stack(part,axis=1))
        results.append(np.stack(blocks,axis=2))
    x=np.concatenate(results)
    def metrics(z):
        # Mean zero by reflection. Errors use independent three-block replicates.
        y,zz,minus,plus,hminus,hplus=np.moveaxis(z,-1,0)
        return np.stack([np.mean(y*y,axis=1)/2,np.sum(y,axis=1)**2/6,
                        np.mean(zz*zz,axis=1)/2,np.sum(zz,axis=1)**2/6,
                        np.sum((y-zz),axis=1)**2/3,
                        np.mean(zz[:,:-1]*zz[:,1:],axis=1),-np.mean(minus[:,:-1]*plus[:,1:],axis=1),
                        zz[:,0]*zz[:,2],-minus[:,0]*plus[:,2],np.mean(minus**2+plus**2,axis=1)/2],axis=1)
    v,u=metrics(x[:,0]),metrics(x[:,1])
    assert ledger<3e-10 and ident<2e-10
    return dict(n=n,M=m,epsilon=eps,tau=tau,steps_fine_coarse=Ns,count=count,seed=seed,
                kappa=kappa,b=b,max_discrete_energy_error=float(ledger),max_wave_equation_error=float(ident),
                transfer_row_unitarity_endpoint_errors=[v[1] for v in models],
                fine=[stats(i) for i in v.T],coarse=[stats(i) for i in u.T],
                paired_fine_minus_coarse=[stats(i) for i in (v-u).T],
                causal_identity_paired_residual=[stats(v[:,5]-v[:,6]),stats(v[:,7]-v[:,8])])


if __name__=='__main__':
    data=dict(method='Independent original Gibbs draws; three consecutive equal blocks, two step sizes sharing increments. Implicit discrete gradient with centered Langevin force. Finite discretization is not assumed to preserve Gibbs; no limiting DC inference.',
              columns=['V_one','V_three','filtered_one','filtered_three','mean_square_total_filter_error',
                       'adjacent_ZZ','adjacent_minus_NN','separated_ZZ','separated_minus_NN','nonlinear_readout_variance'],
              runs=[slab(3,3,9.,75,10333,128),slab(5,4,15.,125,10354,128)])
    print(json.dumps(data,indent=2,sort_keys=True,allow_nan=False))
