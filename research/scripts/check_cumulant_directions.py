"""Test a complete basis (all even transverse directions and axial lags),
the face Gram matrix, and the prescribed shrinking angular window mass."""
import json,itertools
import numpy as np
from check_interior_cumulant import solve,train,sym
from check_reverse import stiffness,draw

def gram(n,m,seed):
    D=m*m;N=n+1;K=stiffness(n,m);e=n**-.5;V=len(K)
    rng=np.random.default_rng(seed);chol=np.linalg.cholesky(np.linalg.inv(K))
    S=train(n,m,K,e,chol,rng,16384);c=S.diagonal()
    q,p=draw(rng,64,chol,e)[:2];q=q[::2];p=p[::2]
    force=q@K+e*q**3
    h=np.minimum(np.arange(N),n-np.arange(N));depth=np.repeat(h,D)
    face=depth==0;rows=[];ref=[];cost=[];mx=0
    G=np.where(face[:,None],np.where(face[None,:],1.,2.),0.)
    theta=2*np.pi*np.arange(m)/m
    # Each input is one axial lag times a transverse cosine product of unit RMS.
    for l,i,j in itertools.product(range(1,n-1),range(m//2+1),range(m//2+1)):
        def kernel(a):
            u=np.cos(theta*a);u/=np.linalg.norm(u)
            return u[(np.arange(m)[:,None]-np.arange(m))%m]
        P=np.kron(kernel(i),kernel(j))
        A=np.kron(np.eye(N,k=-l)-np.eye(N,k=l),P)
        R,stats=solve(n,m,K,e,S,A);R0=A@K/(2*m)
        # Compare the pointwise connected polynomial to -Hamiltonian(g) - p^T R p.
        u=-e*((q**3-3*c*q)*(q@R.T)-3*q*q*(R*S).sum(1)).sum(1)
        dt=1.e-17
        g=((p+1j*dt*force)*((q-1j*dt*p)@R.T)).sum(1)
        mx=max(mx,stats['residual'],float(np.max(abs(u+g.imag/dt+(p*(p@R.T)).sum(1)))))
        rows.append(np.r_[(G*sym(R))[face].ravel(),(R[face]@np.linalg.cholesky(S)).ravel()])
        ref.append(np.r_[(G*sym(R0))[face].ravel(),(R0[face]@chol).ravel()])
        cost.append(((R-R0)*np.exp(.1*np.minimum.outer(depth,depth))/e).ravel())
    # Orthonormal real-space displacement basis; compare also with the sine metric directly.
    L=np.kron(np.eye(n-2),stiffness(1,m)[:D,:D]+3*np.eye(D))
    L+=np.kron(-2*(np.eye(n-2,k=1)+np.eye(n-2,k=-1)),np.eye(D))
    # Compress physical transverse displacement to the reflection-even part.
    U=np.array([np.kron(kernel(i),kernel(j))[0] for i,j in itertools.product(range(m//2+1),repeat=2)])
    U=np.kron(np.eye(n-2),U);W=U@L@U.T/2
    bare=np.array(ref)@np.array(ref).T;real=np.array(rows)@np.array(rows).T
    assert max(mx,np.max(abs(W-bare)))<3.e-10
    vals,Q=np.linalg.eigh(W);J=(Q*vals**-.5)@Q.T
    g=np.linalg.eigvalsh(J@real@J)
    return dict(n=n,M=m,seed=seed,static_samples=16384,directions=len(W),identity_error=mx,
        bare_gram_error=float(np.max(abs(W-bare))),gram_ratio=[float(g.min()),float(g.max())],
        weighted_correction_op_over_epsilon=float(np.linalg.norm(cost,2)))

def mass(n):
    # No continuum quadrature. Axial sine basis and the entire finite transverse grid.
    k=2*np.pi*np.arange(n)/n;z=np.arange(1,n-1)*np.pi/(n-1)
    a=9-2*np.cos(k[:,None])-2*np.cos(k)
    w=np.array([np.mean(np.sin(t)**2/(a-4*np.cos(t)))/(n-1) for t in z])
    return dict(n=n,M=n,total=float(w.sum()),edge=[dict(angle=x,mass=float(w[np.minimum(z,np.pi-z)<=x].sum()))
                                         for x in [.1,.2,.4]])
if __name__=='__main__':
    print(json.dumps(dict(gram=[gram(n,m,149000+100*n+m) for n,m in [(4,2),(8,3),(16,2)]],
                          angular_mass=[mass(n) for n in [64,128,256,512]]),indent=2))
