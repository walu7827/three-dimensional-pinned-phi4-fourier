"""Prepared heat response of four physical normal coordinates in the true slab.
Use a harmonic polynomial identity, pay the actual cubic-force and face terms.
Labels are distinct, so no harmonic trace subtractions are needed."""
import itertools,json
import numpy as np
from check_section_response import layer
from check_reverse import draw
bits=np.array(list(itertools.product([0,1],repeat=4)));b4=np.eye(16)[-1]
def decompose(w,eta):
    T=np.zeros((16,16));a=np.zeros(16)
    pos={tuple(t):i for i,t in enumerate(bits)}
    for j,t in enumerate(bits):
        for i in range(4):
            tt=t.copy();tt[i]=1-tt[i];T[pos[tuple(tt)],j]=w[i]*(1 if t[i] else -1)
    for i,j,sg in [(0,1,1),(1,0,-1)]:
        for k,l,sh in [(2,3,1),(3,2,-1)]:
            t=[0]*4;t[j]=t[l]=1;a[pos[tuple(t)]]+=sg*sh/(w[i]*w[k])
    ev,U=np.linalg.eigh(1j*T);near=abs(ev)<=eta;P=(U[:,near]@U[:,near].conj().T).real
    denom=b4@P@b4;c=(b4@P@a)/denom if denom>1e-12 else 0.
    z=a-c*b4;h=(U[:,~near]@(1j*(U[:,~near].conj().T@z)/ev[~near])).real;r=P@z
    assert np.linalg.norm(a-c*b4-r-T@h)<1e-11
    return a,c,r,h,int(sum(near)//2)
def run(n,M,eta,seed,count=768):
    K,e,c,H=layer(n,M);D=M*M;N=n+1;P=np.kron(np.eye(N),np.ones((D,1))/M)
    ev,U=np.linalg.eigh(P.T@H@P);labs=[0,2,3,4];w=np.sqrt(ev[labs]);U=P@U[:,labs]
    # Fix the phase of the modes by their left-end displacement.
    U*=np.where(U[0]>0,1.,-1.);a,b,r,h,nr=decompose(w,eta)
    rng=np.random.default_rng(seed);ch=np.linalg.cholesky(np.linalg.inv(K));face=np.r_[0:D,n*D:N*D]
    weights=np.repeat([.25,-.25],D);gram=U[face].T@U[face];dt0=1/24;times=np.array([n,2*n])
    bathprime=U[face].T@((2*weights)[:,None]*U[face])
    def primitive(q,p,g=None):
        coords=np.stack([(q@U)*w,p@U],axis=-1)
        t=coords[:,np.arange(4)[:,None],bits.T]
        val=np.prod(t,axis=1)@h
        if g is None:return val
        correction=0*val
        for i,j in itertools.combinations(range(4),2):
            correction+=g[i,j]*(np.prod(t[:,[v for v in range(4) if v not in (i,j)]],axis=1)@(h*bits[:,i]*bits[:,j]))
        return val,correction
    def read(q,p):
        qv=(q@U)*w;pv=p@U;coords=np.stack([qv,pv],axis=-1)
        t=coords[:,np.arange(4)[:,None],bits.T]
        f=np.prod(t,axis=1)
        der=np.stack([(np.prod(np.delete(t,j,axis=1),axis=1)@(h*bits[:,j])) for j in range(4)],axis=1)
        diffusion=np.zeros(len(q),dtype=q.dtype)
        for i,j in itertools.combinations(range(4),2):
            coeff=h*bits[:,i]*bits[:,j]
            diffusion+=2*gram[i,j]*(np.prod(t[:,[k for k in range(4) if k not in (i,j)]],axis=1)@coeff)
        anh=e*np.sum(((q**3-3*c*q)@U)*der,axis=1)
        ou=np.sum((p[:,face]@U[face])*der,axis=1)-diffusion
        return np.column_stack([f@a,b*f[:,-1],f@r,f@h,anh,ou])
    out=[]
    for _ in range(count//32):
        q,p=draw(rng,32,ch,e)[:2];q=q[::2];p=p[::2]
        st=[[q.copy(),p.copy(),0*q,0*p,np.zeros((32,7)),np.column_stack([np.zeros((32,6)),2*primitive(q,p,bathprime)[1]]),np.zeros(32)] for k in range(2)]
        obs=np.zeros((32,2,len(times),9))
        for j in range(1,12*times[-1]+1):
            za,zb=rng.normal(size=(2,32,len(face)));zc=(np.exp(-dt0)*za+zb)/np.sqrt(1+np.exp(-2*dt0))
            for k,ns in enumerate(((za,zb),(zc,))):
                q,p,y,u,acc,prev,mart=st[k];dt=(1+k)*dt0;d=np.exp(-dt);g=np.sqrt(-np.expm1(-2*dt))
                def kick():
                    p[:]-=dt/2*(q@K+e*q**3);u[:]-=dt/2*(y@K+3*e*q*q*y)
                for zz in ns:
                    kick();q+=dt/2*p;y+=dt/2*u
                    qz=q+1e-19j*y;pm=p+1e-19j*u;pm[:,face]*=d
                    expect,corr=primitive(qz,pm,gram+1e-19j*bathprime)
                    p[:,face]=d*p[:,face]+g*zz;u[:,face]=d*u[:,face]+g*zz*weights
                    mart+=(primitive(qz,p+1e-19j*u)-expect-g*g*corr).imag/1e-19
                    q+=dt/2*p;y+=dt/2*u;kick()
                    now=read(q+1e-19j*y,p+1e-19j*u).imag/1e-19
                    now=np.column_stack([now,2*primitive(q,p,bathprime)[1]])
                    acc+=dt/2*(now+prev);prev[:]=now
                if j in 12*times:
                    t=j/12;v=acc/t;end=now[:,3]/t
                    obs[:,k,list(times).index(t)]=np.column_stack([v[:,0],v[:,1],v[:,2],end,v[:,4],v[:,5],
                                                              v[:,0]-v[:,1]-v[:,2]+end+v[:,4]+v[:,5],mart/t+v[:,6],
                                                              v[:,0]-v[:,1]-v[:,2]+end+v[:,4]+v[:,5]-mart/t-v[:,6]])
        out.append(obs)
    z=np.concatenate(out)
    def stat(v):return dict(mean=v.mean(0).tolist(),se=(v.std(0,ddof=1)/np.sqrt(count)).tolist())
    return dict(n=n,M=M,epsilon=e,paths=count,seed=seed,width=eta,axial_modes=labs,opposite_phase_pairs=nr,
                momentum_test_multiplier=b,unmatched_norm=float(np.linalg.norm(r)),times=times.tolist(),
                steps=[dt0,2*dt0],columns=['angular','all_p','unmatched','endpoint_rate','quartic_force',
                                          'bath_OU','balance','OU_martingale_and_diffusion_derivative','controlled_balance'],fine=stat(z[:,0]),coarse_minus_fine=stat(z[:,1]-z[:,0]))
if __name__=='__main__':print(json.dumps([run(4,2,.36,146042),run(5,3,.8,146053)],indent=2))
