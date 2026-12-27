"""Original deterministic-bulk slab, only the two Langevin faces randomized.
Paired bath-temperature tangent for a non-Killing stress, a fourth Hermite
reading, and a product of angular momenta in the interior."""
import json
import numpy as np
from check_reverse import stiffness,draw

def run(n,M,seed,count=2048):
    N=n+1;D=M*M;e=n**-.5;K=stiffness(n,M);ch=np.linalg.cholesky(np.linalg.inv(K))
    rng=np.random.default_rng(seed);faces=np.r_[0:D,n*D:N*D];eta=np.repeat([.25,-.25],D)
    def readings(q,p,y,u):
        force=q@K+e*q**3;df=y@K+3*e*q*q*y
        def side(j):
            sl=slice(j*D,(j+1)*D)
            def layer(w):return w[:,sl].reshape(-1,M,M)
            Q,V,Y,T,F,G=map(layer,(q,p,y,u,force,df))
            def nei(x):return np.roll(x,-1,axis=1)
            def contrast(x):return (x-nei(x))/np.sqrt(2.)
            z,v,dy,dv,f,ff=map(contrast,(Q,V,Y,T,F,G))
            torque=Q*nei(V)-nei(Q)*V
            td=Y*nei(V)+Q*nei(T)-nei(Y)*V-nei(Q)*T
            # sqrt(3)*Psi2(div A), 2*Psi4(d A), endpoint Psi3(A), Killing read.
            return np.stack([np.sqrt(1.5)*(2*v*dv*(z*f-1)+(v*v-1)*(dy*f+z*ff)),
                8/np.sqrt(24)*(v**3-3*v)*dv,
                (dy*(v**3-3*v)+3*z*(v*v-1)*dv)/np.sqrt(6),
                (2*torque*td-2*(Q*Y+nei(Q)*nei(Y)))/np.sqrt(2)],axis=-1).mean((1,2))
        return (side(1)-side(n-1))/2
    h=1/24;times=np.array([n,3*n,6*n]);out=[]
    for _ in range(count//32):
        q,p=draw(rng,32,ch,e)[:2];q=q[::2];p=p[::2]
        states=[[q.copy(),p.copy(),q*0,p*0,np.zeros((32,4)),np.zeros((32,4))] for i in range(2)]
        rec=np.zeros((32,2,3,5))
        for j in range(1,12*times[-1]+1):
            za,zb=rng.standard_normal((2,32,2*D));zc=(np.exp(-h)*za+zb)/np.sqrt(1+np.exp(-2*h))
            for k,zz in enumerate(((za,zb),(zc,))):
                q,p,y,u,acc,prev=states[k];dt=h*(k+1);dec=np.exp(-dt);g=np.sqrt(-np.expm1(-2*dt))
                for znoise in zz:
                    def kick():
                        p[:]-=dt/2*(q@K+e*q**3);u[:]-=dt/2*(y@K+3*e*q*q*y)
                    kick();q+=dt/2*p;y+=dt/2*u
                    p[:,faces]=dec*p[:,faces]+g*znoise;u[:,faces]=dec*u[:,faces]+g*znoise*eta
                    q+=dt/2*p;y+=dt/2*u;kick()
                    now=readings(q,p,y,u);acc+=dt/2*(now+prev);prev[:]=now
                if j in times*12:
                    t=j/12;i=np.where(times==t)[0][0];raw=acc/t
                    rec[:,k,i]=np.column_stack([raw[:,0],raw[:,1],now[:,2]/t,
                                               raw[:,0]-raw[:,1]+now[:,2]/t,raw[:,3]])
        out.append(rec)
    z=np.concatenate(out)
    def stats(x):return dict(mean=x.mean(axis=0).tolist(),se=(x.std(axis=0,ddof=1)/np.sqrt(count)).tolist())
    return dict(n=n,M=M,epsilon=e,seed=seed,paths=count,times=times.tolist(),steps=[h,2*h],
                columns=['non_Killing_stress','fourth_momentum','endpoint_cubic_rate','balance_error','Killing_rotation_square'],
                description='all transverse neighbor contrasts, averaged within each of layers 1 and n-1; mirror half-difference',
                fine=stats(z[:,0]),coarse_minus_fine=stats(z[:,1]-z[:,0]))
if __name__=='__main__':
    print(json.dumps([run(4,2,144042),run(5,3,144053)],indent=2))
