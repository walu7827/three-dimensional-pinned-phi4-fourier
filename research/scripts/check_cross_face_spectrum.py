"""Physical finite-time response to warming the right bath. Compare an OU noise
amplitude derivative, the signed equilibrium heat covariance, and the linear
reference. Equilibrium initial states are sampled independently by rejection."""
import json
import numpy as np
from check_reverse import draw
from check_section_response import layer
def run(n,M,seed,S=1536):
    assert S > 1 and S % 64 == 0
    N=n+1;D=M*M;K,e,_,H=layer(n,M);C=np.linalg.cholesky(np.linalg.inv(K))
    idx=np.r_[np.arange(D),np.arange(n*D,N*D)]
    neg=np.array([(-(k//M)%M)*M+(-(k%M)%M) for k in range(D)])
    orbs=[list(dict.fromkeys([k,int(neg[k])])) for k in range(D) if k<=neg[k]]
    sizes=np.array([len(x) for x in orbs]);rng=np.random.default_rng(seed);h=1/24
    def ft(x):return np.fft.fft2(x.reshape(len(x),-1,M,M),axes=(-2,-1),norm='ortho').reshape(len(x),-1,D)
    def orbit(x):return np.stack([x[:,l].mean(axis=-1) for l in orbs],axis=-1)
    def eng(q,p):return np.sum((q@K)*q/2+p*p/2+e*q**4/4,axis=1)
    out=[];times=[n,3*n,6*n]
    for _ in range(S//64):
        q,p=draw(rng,64,C,e)[:2];q=q[::2];p=p[::2]
        en=eng(q,p);states=[[q.copy(),p.copy(),0*q,0*p] for _ in range(2)]
        heat=np.zeros((2,64,2,D));tgt=np.zeros((2,64,D))
        rows=np.zeros((2,len(times),64,len(orbs),7))
        for j in range(12*times[-1]):
            z1,z2=rng.standard_normal((2,64,2*D));zc=(np.exp(-h)*z1+z2)/np.sqrt(1+np.exp(-2*h))
            for a,zz in enumerate(((z1,z2),(zc,))):
                dt=h*(1+a);q,p,y,v=states[a]
                def kick():
                    v[:]-=dt/2*(y@K+3*e*q*q*y);p[:]-=dt/2*(q@K+e*q**3)
                for z in zz:
                    old=2*(ft(p[:,:D])[:,0].conj()*ft(v[:,:D])[:,0]).real
                    kick();q+=dt/2*p;y+=dt/2*v
                    before=ft(p[:,idx]);g=np.sqrt(-np.expm1(-2*dt))
                    p[:,idx]=np.exp(-dt)*p[:,idx]+g*z
                    v[:,idx]*=np.exp(-dt);v[:,-D:]+=g*z[:,D:]/2
                    heat[a]+=(abs(ft(p[:,idx]))**2-abs(before)**2)/(2*M)
                    q+=dt/2*p;y+=dt/2*v;kick()
                    new=2*(ft(p[:,:D])[:,0].conj()*ft(v[:,:D])[:,0]).real
                    tgt[a]+=dt*(old+new)/2
                if (j+1)/12 in times:
                    t=(j+1)/12;L,R=heat[a,:,0],heat[a,:,1];dQ=(L-R)/2
                    # A reflected copy of every record reduces the variance
                    # and enforces the mirror relation without changing its mean.
                    cross=-D*(L*R.sum(1)[:,None]+R*L.sum(1)[:,None])/(4*t)
                    total=D*dQ*dQ.sum(1)[:,None]/(2*t)
                    store=D*(L+R)*(eng(q,p)-en)[:,None]/(8*t*M)
                    bath_store=D*(L+R)*(L+R).sum(1)[:,None]/(8*t)
                    # raw labels are aggregated as densities (per mode)
                    rows[a,times.index(t)]=np.stack([orbit(x) for x in (tgt[a]/t,cross,total,store,total-cross-store,total-cross-bath_store,tgt[a]/t-cross)],-1)
        out.append(rows)
    vals=np.concatenate(out,axis=2)
    def stats(x):return dict(mean=x.mean(1).tolist(),se=(x.std(1,ddof=1)/np.sqrt(S)).tolist())
    # Independent linear transfer for the self-consistent Hartree board.
    ref=[];coords=np.indices((M,M)).reshape(2,-1).T;I=np.eye(N);Z=I*0
    for orb in orbs:
        ph=np.exp(2j*np.pi*coords@coords[orb[0]]/M)/M
        F=np.kron(I,ph[:,None]);Kk=(F.conj().T@H@F).real
        df=I*0;df[0,0]=df[-1,-1]=1;A=np.block([[Z,I],[-Kk,-df]])
        lam,U=np.linalg.eig(A);V=np.linalg.inv(U);weights=U[N,:]*V[:,2*N-1]
        f=lam[:,None]+lam;w=weights[:,None]*weights
        ref.append([float(2*np.sum(w*(np.expm1(t*f)-t*f)/(t*f*f)).real) for t in times])
    return dict(n=n,M=M,epsilon=e,seed=seed,independent_paths=S,times=times,steps=[h,2*h],orbits=orbs,
      columns=['right_noise_tangent','opposite_face_heat','net_heat','energy_storage','energy_balance_error','mirror_identity_error','tangent_minus_opposite'],
      fine=stats(vals[0]),paired_step_change=stats(vals[1]-vals[0]),hartree=np.array(ref).T.tolist())
if __name__=='__main__':print(json.dumps([run(3,2,140032),run(4,3,140043)],indent=2))
