"""R151. Signed interior curvature transfer and endpoint on original slabs.
No estimate of stationary response from a short trajectory. Run single BLAS thread.
"""
import json
import numpy as np
from check_reverse import stiffness, draw
from check_same_center_heat import angular


def matrices(n, m):
    D = m*m
    _, beta = angular(n,m)
    fft = np.fft.fft2(np.eye(D).reshape(D,m,m),norm='ortho').reshape(D,D)
    W = [(fft.conj().T@(b[:,None]*fft)).real for b in beta.T]
    # Masks are chosen before reading the response. Central half uses midpoint.
    S = np.zeros((3,(n+1)*D,(n+1)*D))
    Z = np.zeros_like(S)
    layer = lambda i:slice(i*D,(i+1)*D)
    for j in range(1,n):
        for i in range(j+1,n):
            l = i-j
            for h,take in enumerate([True,l==1,n <= 2*(i+j) <= 3*n]):
                if not take: continue
                w = W[l-1]
                S[h,layer(i),layer(j)] += w
                for a,b,sign in [(i,j+1,1),(i+1,j,-1),(i-1,j,-1),(i,j-1,1)]:
                    Z[h,layer(a),layer(b)] += sign*w
    S -= S.transpose(0,2,1).copy()
    sym = lambda x:(x+x.transpose(0,2,1))/2
    err = np.max(abs(sym(S@stiffness(n,m))+sym(Z)))
    assert err < 1.e-12,err
    return S/D,sym(Z)/D,float(err)


def run(n,m,seed,count=256):
    D=m*m
    K=stiffness(n,m)
    eps=n**-.5
    S,Z,err=matrices(n,m)
    root=np.linalg.cholesky(np.linalg.inv(K))
    rng=np.random.default_rng(seed)
    faces=np.r_[0:D,n*D:(n+1)*D]
    sign=np.repeat([1.,-1.],D)
    def advance(q,p,d,v,h,noise):
        def kick(q,p,d,v):
            return p-h/2*(q@K+eps*q**3),v-h/2*(d@K+3*eps*q*q*d)
        p,v=kick(q,p,d,v)
        q,d=q+h/2*p,d+h/2*v
        r,amp=np.exp(-h),np.sqrt(-np.expm1(-2*h))
        p[:,faces]=r*p[:,faces]+amp*noise
        v[:,faces]=r*v[:,faces]+amp*noise*sign/4
        q,d=q+h/2*p,d+h/2*v
        p,v=kick(q,p,d,v)
        return q,p,d,v
    def observe(q,p,d,v,end):
        ps,vs=p@S,v@S
        tau=3*eps*(vs*(q*q*p)+ps*(q*q*v+2*q*d*p)).sum(-1)
        diff=2*((p@Z)*v).sum(-1)
        ep=(vs*(q@K+eps*q**3)+ps*(d@K+3*eps*q*q*d)).sum(-1) if end else 0*tau
        return np.stack([tau,diff,ep],-1).transpose(1,0,2)
    def coarse(x,h):
        r=np.exp(-h)
        return (r*x[::2]+x[1::2])/np.sqrt(1+r*r)
    rows=[]
    assert count%32==0
    for _ in range(count//32):
        q,p=draw(rng,32,root,eps)[:2]
        q,p=q[::2],p[::2]
        z=rng.normal(size=(8*n*48,len(q),len(faces)))
        mid=coarse(z,1/48)
        levels=[]
        for rate,path in [(12,coarse(mid,1/24)),(24,mid),(48,z)]:
            state=q,p,0*q,0*p
            total=old=np.zeros((len(q),3,3))
            readings=[]
            for j,noise in enumerate(path,1):
                state=advance(*state,1/rate,noise)
                end=j in (2*n*rate,8*n*rate)
                cur=observe(*state,end)
                total=total+(old+cur)/2
                old=cur
                if end:
                    val=total/j
                    val[:,:,2]=cur[:,:,2]*rate/j
                    rem=val[:,:,1]-val[:,:,0]+val[:,:,2]
                    readings.append(np.concatenate([val,rem[:,:,None]],2))
            levels.append(np.stack(readings,1))
        rows.append(np.stack(levels,1))
    x=np.concatenate(rows)
    def stats(v):
        return dict(mean=v.mean(0).tolist(),se=(v.std(0,ddof=1)/np.sqrt(count)).tolist())
    return dict(n=n,M=m,epsilon=eps,seed=seed,paths=count,matrix_error=err,
                rates=[12,24,48],times_over_n=[2,8],masks=['all','gap_one','central_half'],
                columns=['torque','moment_difference','endpoint','balance_error'],
                fine=stats(x[:,2]),middle_minus_fine=stats(x[:,1]-x[:,2]),
                coarse_minus_middle=stats(x[:,0]-x[:,1]),
                late_minus_early=stats(x[:,2,1]-x[:,2,0]),
                outside_center=stats(x[:,2,:,0]-x[:,2,:,2]),
                beyond_gap_one=stats(x[:,2,:,0]-x[:,2,:,1]))


def kernel_test(N):
    # Two even momentum moments distinguish the two collision invariants.
    k=2*np.pi*(np.arange(N)+.5)/N
    c=np.cos(k)
    inv=(7-2*(c[:,None,None]+c[None,:,None]+c[None,None,:]))**(-.5)
    f=inv.mean((1,2))
    W=np.stack([1-np.cos(2*k),np.cos(k)-np.cos(3*k)])
    L=W@np.stack([np.ones(N),f],1)/N
    assert L[1,1] > 0 and np.linalg.det(L)>0
    return dict(N=N,matrix=L.tolist(),least_singular=float(np.linalg.svd(L,compute_uv=False)[-1]))


if __name__=='__main__':
    print(json.dumps(dict(kernel=[kernel_test(N) for N in [16,32,64,128]],
                          slabs=[run(5,2,151502),run(7,3,151703)]),indent=2))
