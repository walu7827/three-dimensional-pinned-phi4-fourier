"""Original equilibrium slab, two-face temperature tangent, common-noise BAOAB.
Local angular momentum and a divergence-free position test in the interior."""
import json
import numpy as np
from check_reverse import draw,stiffness

def run(n,M,seed,paths=1024):
    rng=np.random.default_rng(seed);D=M*M;e=n**-.5;K=stiffness(n,M)
    ch=np.linalg.cholesky(np.linalg.inv(K));face=np.r_[0:D,n*D:(n+1)*D];weights=np.repeat([.25,-.25],D)
    ts=np.array([n,3*n]);step=1/24;out=[]
    def read(q,p):
        f=q@K+e*q**3;fp=p@K+3*e*q*q*p
        def block(j):
            ix=slice(j*D,(j+1)*D)
            def couple(x):
                a=x[:,ix].reshape(-1,M,M);return a,np.roll(a,-1,axis=1)
            x,y=couple(q);u,v=couple(p);a,b=couple(f);ap,bp=couple(fp)
            H=x*y**3-x**3*y;hx=y**3-3*x*x*y;hy=3*x*y*y-x**3
            B=b*H-hy;C=-a*H+hx;dH=hx*u+hy*v;xy=3*(y*y-x*x)
            dB=bp*H+b*dH-xy*u-6*x*y*v;dC=-ap*H-a*dH-6*x*y*u+xy*v
            L=x*v-y*u;tau=y*a-x*b
            return np.stack([L*L-x*x-y*y,2*L*tau-2*(x*u+y*v),
                          -2*e*L*H,u*B+v*C,u*dB+v*dC-a*B-b*C],axis=-1).mean((1,2))
        return (block(1)-block(n-1))/2
    for j in range(paths//32):
        q,p=draw(rng,32,ch,e)[:2];q=q[::2];p=p[::2]
        st=[[q.copy(),p.copy(),q*0,p*0,np.zeros((32,5)),np.zeros((32,5))] for _ in range(2)]
        obs=np.zeros((32,2,len(ts),7))
        for it in range(1,12*ts[-1]+1):
            za,zb=rng.normal(size=(2,32,len(face)));zc=(np.exp(-step)*za+zb)/np.sqrt(1+np.exp(-2*step))
            for k,nn in enumerate(((za,zb),(zc,))):
                q,p,y,u,acc,prev=st[k];dt=step*(1+k);d=np.exp(-dt);g=np.sqrt(-np.expm1(-2*dt))
                def kick():
                    p[:]-=dt/2*(q@K+e*q**3);u[:]-=dt/2*(y@K+3*e*q*q*y)
                for noise in nn:
                    kick();q+=dt/2*p;y+=dt/2*u
                    p[:,face]=d*p[:,face]+g*noise;u[:,face]=d*u[:,face]+g*noise*weights
                    q+=dt/2*p;y+=dt/2*u;kick()
                    cur=read(q+1e-19j*y,p+1e-19j*u).imag/1e-19
                    acc+=dt/2*(cur+prev);prev[:]=cur
                if it in 12*ts:
                    t=it/12;i=list(ts).index(t)
                    obs[:,k,i]=np.column_stack([acc[:,0]/t,acc[:,1]/t,acc[:,2]/t,cur[:,0]/t,
                                                 (acc[:,1]-cur[:,0])/t,acc[:,4]/t,(acc[:,4]-cur[:,3])/t])
        out.append(obs)
    a=np.concatenate(out)
    def stats(z):return dict(mean=z.mean(0).tolist(),se=(z.std(0,ddof=1)/np.sqrt(paths)).tolist())
    return dict(n=n,M=M,seed=seed,paths=paths,epsilon=e,steps=[step,2*step],times=ts.tolist(),
                columns=['centered_L2_average','total_torque_rate','onsite_torque_rate','endpoint_L2_rate',
                         'angular_balance_error','solenoidal_stress_average','solenoidal_balance_error'],
                fine=stats(a[:,0]),coarse_minus_fine=stats(a[:,1]-a[:,0]))
if __name__=='__main__':print(json.dumps([run(4,2,145042),run(5,3,145053)],indent=2))
