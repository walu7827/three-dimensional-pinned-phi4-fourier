"""Independent stationary three-dimensional quartic starts, two original OU baths.
Test the integrated time derivative of the quartic face potential. In the same-bath
stationary Hartree reference the tested correlation is exactly zero by Wick degree."""
import json
import numpy as np
from check_reverse import draw
from check_section_response import layer


def run(n,m,seed,N=2048):
    K,e,c,H=layer(n,m);L=len(K);D=m*m;I=np.r_[np.arange(D),np.arange(L-D,L)];sg=np.repeat([1.,-1.],D)
    C=np.linalg.cholesky(np.linalg.inv(K));rng=np.random.default_rng(seed)
    def obs(q,p):
        x=q[:,I];u=p[:,I];v=(x**4-6*c[I]*x*x+3*c[I]**2)@sg*e/(4*m)
        # T = -L, so the momentum-linear insertion is minus the path derivative.
        g=-(u*(x**3-3*c[I]*x))@sg*e/m
        b=(u*u-1)@sg/(2*m)
        return v,g,b
    t=n*np.array([.5,1.,2.]);dt=1/32;dec=np.exp(-dt);out=[]
    for _ in range(N//32):
        q,p,*_=draw(rng,32,C,e);q=q[::2];p=p[::2];q0,g0,b0=obs(q,p)
        eta=rng.normal(size=(64*n,32,len(I)));batch=[]
        for h,innov in [(dt*2,(dec*eta[::2]+eta[1::2])/np.sqrt(1+dec**2)),(dt,eta)]:
            x=q.copy();v=p.copy(); force=x@K+e*x**3
            old=(q0,g0,b0);ac=np.zeros((32,3,4));hist=[]
            for j,z in enumerate(innov):
                v-=h*force/2;x+=h*v/2;v[:,I]=np.exp(-h)*v[:,I]+np.sqrt(-np.expm1(-2*h))*z;x+=h*v/2
                force=x@K+e*x**3;v-=h*force/2
                cur=obs(x,v)
                mask=(j*h<t-1e-12)[None,:];w0=np.maximum(1-j*h/t,0);w1=np.maximum(1-(j+1)*h/t,0)
                tri=lambda a,b:h/2*(a[:,None]*w0+b[:,None]*w1)
                avg=lambda a,b:h/2*(a+b)[:,None]*mask/t
                ac[:,:,0]+=g0[:,None]*tri(old[2],cur[2]);ac[:,:,1]+=q0[:,None]*avg(old[2],cur[2])
                ac[:,:,2]-=b0[:,None]*tri(old[1],cur[1]);ac[:,:,3]+=b0[:,None]*avg(old[0],cur[0]);old=cur
            # <q0,b0>=0 exactly. Subtract the sample product only in the pathwise check.
            ac[:,:,3]-=(b0*q0)[:,None];batch.append(ac)
        out.append(np.stack(batch,axis=1))
    x=np.concatenate(out)
    def stats(a):return dict(mean=a.mean(0).tolist(),se=(a.std(0,ddof=1)/np.sqrt(len(a))).tolist())
    y=x[:,1];return dict(n=n,M=m,epsilon=e,N=N,seed=seed,dt=dt,times=t.tolist(),
        triangular=stats(y[:,:,0]),potential_average=stats(y[:,:,1]),stationarity_test=stats(y[:,:,0]-y[:,:,1]),
        reversed_pathwise_test=stats(y[:,:,2]-y[:,:,3]),fine_minus_coarse=stats((x[:,1]-x[:,0])[:,:,0]))
if __name__=='__main__':print(json.dumps([run(4,3,133430),run(6,3,133630)],indent=2))
