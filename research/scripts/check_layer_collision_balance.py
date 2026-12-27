"""True finite slab, bare dynamics and the two temperature derivatives.
Compare a local fourth cumulant with storage and the measured bond currents."""
import json
import numpy as np
from check_reverse import stiffness, draw


def run(n,M,seed,S=768,train=4096):
    D,N,e=M*M,n+1,n**-.5
    K=stiffness(n,M);chol=np.linalg.cholesky(np.linalg.inv(K));rng=np.random.default_rng(seed)
    def sample(count):
        q,p=draw(rng,count,chol,e)[:2]
        return q[::2],p[::2]
    def fit():
        val=np.mean([np.mean(sample(128)[0].reshape(-1,N,D)**2,axis=(0,2))
                     for i in range(train//128)],axis=0)
        return (val+val[::-1])/2
    c,c2=fit(),fit()
    phi=np.sin(2*np.pi*np.arange(N)/n);phi[[0,-1]]=0
    faces=np.r_[np.arange(D),np.arange(n*D,N*D)]
    eta=np.r_[np.ones(D),-np.ones(D)]/4
    def proj(x):
        y=x.reshape(len(x),-1,M,M)
        return (y.mean(axis=-2,keepdims=True)-y/M).reshape(x.shape)
    def dot(x,y):return (x*y).mean(axis=-1)
    def readings(q,p,y,u):
        q,p,y,u=[i.reshape(-1,N,D) for i in (q,p,y,u)]
        mq,mp=proj(q),proj(p)
        cm=c[None,:,None]
        loss=e*(dot(3*(q*q-cm)*y,mp)+dot(q**3-3*cm*q,proj(u)))
        fit_d=3*e*(c-c2)*(dot(y,mp)+dot(mq,u))
        I=-(dot(mp[:,:-1]+mp[:,1:],np.diff(y,axis=1))+
             dot(proj(u[:,:-1]+u[:,1:]),np.diff(q,axis=1)))/2
        en=dot(u,mp)+(1+3*e*c)*dot(y,mq)
        for axis in [-2,-1]:
            def grad(t):
                t=t.reshape(-1,N,M,M)
                return (np.roll(t,-1,axis)-t).reshape(-1,N,D)
            en+=dot(grad(mq),grad(y))
        ax=dot(np.diff(mq,axis=1),np.diff(y,axis=1))/2
        en[:,:-1]+=ax;en[:,1:]+=ax
        return np.column_stack((loss@phi,I@np.diff(phi),loss[:,:2].sum(1),I[:,1],fit_d@phi)),en
    h=1/24;times=[n,3*n,6*n];arr=[]
    for _ in range(S//32):
        q,p=sample(32);state=[]
        for a in range(2):state.append([q.copy(),p.copy(),0*q,0*p])
        Q=np.zeros((2,32));A=np.zeros((2,32,5));prev=np.zeros_like(A)
        rec=np.zeros((32,2,len(times),10))
        for j in range(12*times[-1]):
            z1,z2=rng.standard_normal((2,32,2*D));zc=(np.exp(-h)*z1+z2)/np.sqrt(1+np.exp(-2*h))
            for a,zs in enumerate(((z1,z2),(zc,))):
                q,p,y,u=state[a];dt=h*(1+a);g=np.sqrt(-np.expm1(-2*dt))
                def kick():
                    u[:]-=dt/2*(y@K+3*e*q*q*y);p[:]-=dt/2*(q@K+e*q**3)
                for z in zs:
                    kick();q+=dt/2*p;y+=dt/2*u
                    old=dot(proj(p[:,:D]),u[:,:D])
                    p[:,faces]=np.exp(-dt)*p[:,faces]+g*z
                    u[:,faces]=np.exp(-dt)*u[:,faces]+g*z*eta
                    Q[a]+=dot(proj(p[:,:D]),u[:,:D])-old
                    q+=dt/2*p;y+=dt/2*u;kick()
                    vals,en=readings(q,p,y,u)
                    A[a]+=dt*(prev[a]+vals)/2;prev[a]=vals
                if (j+1)/12 in times:
                    t=(j+1)/12;bulk,div,layer,flux,fd=A[a].T/t
                    store=en@phi/t;layer_store=en[:,:2].sum(1)/t;hl=Q[a]/t
                    rec[:,a,times.index(t)]=np.stack([bulk,div,store,div-store-bulk,hl,flux,layer,
                                                      layer_store,hl-flux-layer-layer_store,fd],axis=1)
        arr.append(rec)
    data=np.concatenate(arr)
    def stats(x):return dict(mean=x.mean(0).tolist(),se=(x.std(0,ddof=1)/np.sqrt(S)).tolist())
    return dict(n=n,M=M,epsilon=e,seed=seed,paths=S,draws_per_fit=train,times=times,
                steps=[h,2*h],true_variance_fits=[c.tolist(),c2.tolist()],
                test='m=1_{k2=0}-1/M, phi(X)=sin(2*pi*X), left partial volume layers 0 and 1',
                columns=['bulk_collision','bulk_bond_divergence','bulk_storage','bulk_balance_error',
                         'left_bath','bond_1','first_two_layer_collision','first_two_layer_storage',
                         'partial_volume_balance_error','collision_fit2_minus_fit1'],
                fine=stats(data[:,0]),coarse_minus_fine=stats(data[:,1]-data[:,0]))


if __name__=='__main__':
    print(json.dumps([run(4,3,142043),run(5,4,142054)],indent=2))
