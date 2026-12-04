"""R150. Same-centre momentum differences on the physical slab.
Run with OPENBLAS_NUM_THREADS=1. No DC extrapolation from trajectories."""
import json
import numpy as np
from check_reverse import stiffness, draw


def angular(n, m):
    a = 7-2*np.cos(2*np.pi*np.arange(m)/m)
    a = (a[:, None]-2*np.cos(2*np.pi*np.arange(m)/m)).ravel()
    L = (a[:, None, None]+2)*np.eye(n-2)
    L -= 2*(np.eye(n-2, k=1)+np.eye(n-2, k=-1))
    return a, np.linalg.inv(L)[:, :, 0]


def harmonic(n, m):
    # Independent DC solution in all transverse blocks by vectorization.
    a, beta = angular(n, m)
    errors, tail, full = [], [], []
    for k, u in enumerate(a):
        N = n+1
        K = np.diag(np.r_[u-1, np.full(n-1, u), u-1])-np.eye(N,k=1)-np.eye(N,k=-1)
        F = np.diag(np.r_[1., np.zeros(n-1), 1.])
        A = np.block([[0*K, np.eye(N)], [-K, -F]])
        Q = 0*A
        Q[N,N], Q[-1,-1] = 1., -1.
        op = np.kron(A,np.eye(2*N))+np.kron(np.eye(2*N),A)
        S = np.linalg.solve(op,-Q.ravel()).reshape(A.shape)
        B, P = S[N:,:N], S[N:,N:]
        X = B[:,0]
        D = P[:,0]
        err = [abs(0.5-D[0]-X[1])]
        for l in range(1,n-1):
            expected = .5*(l == 1)-(u+2)*X[l]+2*(X[l-1]+X[l+1])
            err.append(abs(D[l]-X[l]+X[l+1]))
            for j in range(1,n-l+1):
                err.extend([abs(B[j+l,j]-X[l]),
                            abs(P[j+l-1,j]-P[j+l,j-1]-expected)])
        errors.append(max(err))
        E = np.array([P[l,1]-P[l+1,0] for l in range(1,n-1)])
        tail.append(abs(.5*beta[k,0]-beta[k,:2]@E[:2]-X[1]))
        full.append(abs(.5*beta[k,0]-beta[k]@E-X[1]))
    assert max(errors)<1.e-10
    return dict(n=n,M=m,recursion_max=max(errors),two_term_max=max(tail),finite_dirichlet_max=max(full))


def actual(n, m, seed, count=512):
    K = stiffness(n,m)
    eps = n**-.5
    chol = np.linalg.cholesky(np.linalg.inv(K))
    rng = np.random.default_rng(seed)
    a, beta = angular(n,m)
    D = m*m
    F = np.r_[0:D,n*D:(n+1)*D]
    sign = np.repeat([1.,-1.],D)
    c = .5*beta[:,0].mean()
    basis = np.fft.fft2(np.eye(D).reshape(D,m,m),norm='ortho').reshape(D,D)
    w = [(basis.conj().T@(b[:,None]*basis)).real for b in beta[:,:2].T]
    def step(q,p,d,v,h,xi):
        def kick(q,p,d,v):
            return p-h/2*(q@K+eps*q**3), v-h/2*(d@K+3*eps*q*q*d)
        p,v = kick(q,p,d,v)
        q,d = q+h/2*p,d+h/2*v
        amp = np.sqrt(-np.expm1(-2*h))
        p[:,F] = np.exp(-h)*p[:,F]+amp*xi
        v[:,F] = np.exp(-h)*v[:,F]+amp*sign*xi/4
        q,d = q+h/2*p,d+h/2*v
        p,v = kick(q,p,d,v)
        return q,p,d,v
    def measure(q,p,d,v):
        force = q@K+eps*q**3
        df = d@K+3*eps*q*q*d
        Q,P,U,V,H,Y = [x.reshape(len(q),n+1,D) for x in (q,p,d,v,force,df)]
        def avg(x): return x.mean(axis=-1)
        def pp(i,j,W=1.):
            if np.ndim(W): return avg((V[:,i]@W)*P[:,j]+(P[:,i]@W)*V[:,j])
            return avg(V[:,i]*P[:,j]+P[:,i]*V[:,j])
        def pf(i,j): return avg(V[:,i]*H[:,j]+P[:,i]*Y[:,j])
        i,j = 2,1
        torque = 3*eps*avg((V[:,i]*P[:,j]+P[:,i]*V[:,j])*(Q[:,j]**2-Q[:,i]**2)
                       +2*P[:,i]*P[:,j]*(Q[:,j]*U[:,j]-Q[:,i]*U[:,i]))
        def read(b): return -sum(pp(b+l,b,W)-pp(b+l+1,b-1,W) for l,W in enumerate(w))
        return np.stack([-.5*(pp(0,0)-pp(n,n)),read(1),read(2),
                         pp(1,1)-pp(2,0),pp(2,2)-pp(3,1),torque,pf(i,j)-pf(j,i)],1)
    rows=[]
    assert count%32==0
    for _ in range(count//32):
        q,p = draw(rng,32,chol,eps)[:2]
        q,p = q[::2],p[::2]
        xi = rng.normal(size=(8*n*32,len(q),len(F)))
        r = np.exp(-1/32)
        aux = np.random.default_rng(np.random.SeedSequence([seed,64,len(rows)])).normal(size=xi.shape)
        f = np.exp(-1/64)
        fine = np.empty((2*len(xi),len(q),len(F)))
        fine[::2] = (f*xi+aux)/np.sqrt(1+f*f)
        fine[1::2] = (xi-f*aux)/np.sqrt(1+f*f)
        both=[]
        for dt,z in [(1/16,(r*xi[::2]+xi[1::2])/np.sqrt(1+r*r)),(1/32,xi),(1/64,fine)]:
            state=q,p,0*q,0*p
            old=total=np.zeros((len(q),7))
            readings=[]
            for j,u in enumerate(z,1):
                state=step(*state,dt,u)
                cur=measure(*state)
                total=total+(dt/2)*(old+cur)
                old=cur
                if j*dt in [2*n,8*n]:
                    v=total/(j*dt)
                    v[:,0]+=.5
                    v[:,1:3]+=c
                    v[:,6]=cur[:,6]/(j*dt)
                    readings.append(np.c_[v,v[:,4]-v[:,3]-v[:,5]+v[:,6],
                                           v[:,1]-v[:,0],v[:,2]-v[:,0]])
            both.append(np.stack(readings,1))
        rows.append(np.stack(both,1))
    x=np.concatenate(rows)
    def stats(z):return dict(mean=z.mean(0).tolist(),se=(z.std(0,ddof=1)/np.sqrt(len(z))).tolist())
    return dict(n=n,M=m,epsilon=eps,seed=seed,independent=count,steps=[1/16,1/32,1/64],times_over_n=[2,8],
                columns=['net','two_terms_j1','two_terms_j2','E1_j1','E1_j2','torque','endpoint',
                         'interior_balance_error','j1_minus_net','j2_minus_net'],
                middle=stats(x[:,1]),paired_coarse_minus_middle=stats(x[:,0]-x[:,1]),
                fine=stats(x[:,2]),paired_middle_minus_fine=stats(x[:,1]-x[:,2]),
                paired_late_minus_early_fine=stats(x[:,2,1]-x[:,2,0]))
if __name__=='__main__':
    print(json.dumps(dict(harmonic=[harmonic(n,m) for n,m in [(5,3),(9,4),(15,5)]],
                          actual=[actual(5,2,150502),actual(7,3,150703)]),indent=2))
