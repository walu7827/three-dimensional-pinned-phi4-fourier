"""Stationary true-Gibbs bracket cost of fixed and state-selected
transverse channels. Samples include both faces, no time extrapolation."""
import json
import numpy as np
from check_reverse import draw,stiffness
def run(n,m,seed):
    K=stiffness(n,m);eps=1/np.sqrt(n);rng=np.random.default_rng(seed)
    chol=np.linalg.cholesky(np.linalg.inv(K));U=[]
    a=7-2*np.cos(2*np.pi*np.arange(m)/m)[:,None]-2*np.cos(2*np.pi*np.arange(m)/m)[None,:]
    # Finite Neumann sum in the same half-line wall kernel as the paper.
    depth=min(2,(n-2)//2);b=np.zeros((n+1,m,m));v=b.copy();v[1]=1/9
    for j in range(depth+1):
        b+=v;vnew=(7-a)[None]*v/9
        vnew[2:]+=2*v[1:-1]/9;vnew[1:-1]+=2*v[2:]/9;v=vnew
    da=np.zeros_like(b);da[:-1]+=b[1:];da-=b
    c=a[None]*b;c[1:]-=b[:-1];c[:-1]-=b[1:]
    # k2+k3=pi on even transverse grids; use the inversion-symmetric
    # anti-diagonal of zero total angle for odd grids.
    axis=np.arange(m);mask=(axis[:,None]+axis[None,:])%m==(m//2 if m%2==0 else 0)
    for _ in range(12):
        q,p,*_=draw(rng,16,chol,eps)
        ft=lambda x:np.fft.fft2(x[::2].reshape(-1,n+1,m,m),axes=(-2,-1),norm='ortho')
        q,p=ft(q),ft(p);noise=np.zeros((len(q),m,m))
        for rev in (1,-1):
            z=np.sum(-da*p[:,::rev]+c*q[:,::rev],axis=1)/(2*m)
            noise+=abs(z)**2
        total=noise.sum((1,2));flat=noise[:,mask].sum(1)
        top=np.partition(noise.reshape(len(q),-1),-m,axis=1)[:,-m:].sum(1)
        U.extend(zip(total,flat,top))
    U=np.array(U);return dict(n=n,M=m,seed=seed,samples=len(U),kernel_steps=depth+1,total_mean=U[:,0].mean(),total_sd=U[:,0].std(ddof=1),line_fraction=U[:,1].mean()/U[:,0].mean(),top_M_fraction=U[:,2].mean()/U[:,0].mean())
if __name__=='__main__':print(json.dumps([run(8,m,1270800+m) for m in [3,4,6]],indent=2))
