"""Finite nonlinear Gibbs checks for the free-face trace and projected time splits.

One transverse site. The first check uses equilibrium covariance only.
The second uses a finite Galerkin chain, not the full trajectory semigroup.
OPENBLAS_NUM_THREADS=1, Python + NumPy. All grids and seeds below.
"""
import json
from functools import lru_cache
from itertools import combinations_with_replacement as cwr
from math import prod
import numpy as np
from check_crossing_tail import exponential


def nodes(N, order):
    x, w = np.polynomial.hermite.hermgauss(order)
    x *= np.sqrt(2.)
    w *= np.exp(-x**4/(4*np.sqrt(N-1)))
    return x, w, np.exp(-.5*(x[:,None]-x[None,:])**2)


def trace(N, order):
    x, w, link = nodes(N,order)
    # Exact chain transfer up to the single-site integration grid.
    right = [np.ones_like(x)]
    for _ in range(N-1):
        v = link@(w*right[-1])
        right.append(v/v.max())
    b = w*right[-1]
    b /= b.sum()
    C = np.empty((N,N))
    A = np.empty((0,len(x)))
    for i in range(N):
        A = np.vstack((A,b*x))
        C[i,:i+1] = C[:i+1,i] = A@x
        if i+1<N:
            V = link*(w*right[N-i-2])
            V /= V.sum(axis=1)[:,None]
            b,A = b@V,A@V
    assert np.max(abs(C-C[::-1,::-1]))<1e-10
    vals, V = np.linalg.eigh(np.linalg.inv(C))
    omega = np.sqrt(vals)
    lo = np.arange(N//4,3*N//4)
    gap = omega[None,:]-omega[lo,None]
    inv = np.divide(1.,gap,out=np.zeros_like(gap),where=gap!=0.)
    left,right = V[0],V[-1]
    signed = [np.max(abs(inv@(left*b))) for b in (left,right)]
    absolute = np.max(abs(inv)@(left*left))
    cross = np.linalg.norm(inv*left*right[lo,None],2)
    # Reconstruct diagonal coefficients of a mirror-even family from one trace.
    rng = np.random.default_rng(6600+N)
    parity = np.sign(left*right)
    U = rng.normal(size=(N,N))*(parity[:,None]==parity)
    U = (U+U.T)/(2*N)
    U[np.diag_indices(N)] += rng.normal(size=N)/np.sqrt(N)
    force = (omega[:,None]-omega[None,:])*U
    off = np.sum(inv*force[:,lo].T*left,axis=1)
    diag = ((left@U)[lo]-off)/left[lo]
    err = max(abs(diag-U.diagonal()[lo]))
    assert err<2e-11
    return dict(N=N,order=order,seed=6600+N,min_trace=np.sqrt(N)*min(abs(left[lo])),
                same=signed[0],opposite=signed[1],absolute=absolute,cross=cross,
                diagonal_mass=np.linalg.norm(diag),reconstruction_error=err)


def matrices(N,order):
    # Center by including the constant before triangular orthonormalization.
    x,w,link = nodes(N,order)
    @lru_cache(None)
    def pos(a):
        v = w*x**a[0]
        for j in a[1:]:
            v = (v@link)*(w*x**j)
        return v.sum()
    @lru_cache(None)
    def moment(a):
        if any(j%2 for j in a[N:]):
            return 0.
        return pos(a[:N])/pos((0,)*N)*prod(prod(range(1,j,2)) for j in a[N:])
    def move(a,i,k):
        b = list(a)
        b[i] += k
        return tuple(b)
    n=N-1
    H=np.eye(N)+np.diff(np.eye(N),axis=0).T@np.diff(np.eye(N),axis=0)
    def drift(a):
        for i in range(N):
            if a[i]:
                yield -n*a[i],move(move(a,i,-1),i+N,1)
            k=a[i+N]
            if not k:
                continue
            b=move(a,i+N,-1)
            for j in np.flatnonzero(H[i]):
                yield n*k*H[i,j],move(b,j,1)
            yield np.sqrt(n)*k,move(b,i,3)
            if i in (0,n):
                yield n*k,a
                if k>1:
                    yield -n*k*(k-1),move(b,i+N,-1)
    basis=[tuple(t.count(i) for i in range(2*N)) for j in (0,2,4)
           for t in cwr(range(2*N),j)]
    def col(a):
        return np.array([moment(tuple(i+j for i,j in zip(a,b))) for b in basis])
    gram=np.stack([col(a) for a in basis],axis=1)
    U=np.linalg.inv(np.linalg.cholesky(gram))
    K=U@np.stack([sum((c*col(b) for c,b in drift(a)),np.zeros(len(basis)))
                  for a in basis],axis=1)@U.T
    # h.X on observable polynomials is diagonal before orthonormalization.
    mark=np.sqrt(n)*np.array([a[N]-a[-1] for a in basis])/2
    L=U@(gram*mark)@U.T
    return K[1:,1:],L[1:,1:],np.array([sum(a)==4 for a in basis[1:]])


def splits(N,order):
    K,L,q=matrices(N,order)
    size=len(K)
    rng=np.random.default_rng(6690+N)
    v=rng.normal(size=size)+1j*rng.normal(size=size)
    v/=np.linalg.norm(v)
    def step(t,compress=False):
        k,l=(K[q][:,q],L[q][:,q]) if compress else (K,L)
        m=len(k)
        A=np.block([[-k,l],[0*k,-k]])
        Z=exponential(t*A)
        return Z[:m,:m],np.sqrt(2/t)*Z[:m,m:]
    def sq(x):
        return np.vdot(x,x).real
    # Exact integral by an augmented matrix at total time, compared with
    # each split. Also compute an intentionally different compressed drift.
    T=1.4
    P,H=step(T)
    a,b=P.T@v,P@v
    ref=np.vdot(a,H@b)
    out=[]
    for frac in ([.17,.57,.26],[.25]*4,[.125]*8):
        data=[step(T*t) for t in frac]
        errors=[]
        def go(pairs,v):
            full=[v]
            cut=[q*v]
            deleted=sq(v-cut[0])
            cost=0.
            for p in pairs:
                e=cut[-1]-full[-1]
                full.append(p@full[-1])
                cut.append(q*(p@cut[-1]))
                deleted+=sq((1-q)*full[-1])
                cost+=sq(e)-sq(p@e)+sq((1-q)*(p@e))
                errors.append(abs(sq(cut[-1]-full[-1])+cost-deleted))
            return full,cut
        aa,ac=go([p.T for p,h in data],a)
        bb,bc=go([p for p,h in data[::-1]],b)
        bb,bc=bb[::-1],bc[::-1]
        def read(u,v):
            return sum(np.sqrt(t)*np.vdot(u[i],h@v[i+1])
                       for i,(t,(_,h)) in enumerate(zip(frac,data)))
        errors.append(abs(read(aa,bb)-ref))
        proj=read(ac,bc)
        # Independent product of marked block matrices with projection at seams.
        W=np.eye(2*size)*np.tile(q,2)
        for t,(p,h) in zip(frac,data):
            W=(W@np.block([[p,np.sqrt(t)*h],[p*0,p]]))*np.tile(q,2)
        errors.append(abs(np.vdot(a,W[:size,size:]@b)-proj))
        if max(frac)==min(frac):
            z=np.mean(bc[1:],axis=0)
            p,h=data[0]
            errors.append(np.linalg.norm(z-q*(p@z)-(bc[-1]-bc[0])/len(frac)))
            errors.append(abs(read([z]*len(ac),bc)-np.sqrt(len(frac))*np.vdot(z,h@z)))
        hard=np.vdot(a[q],step(T,True)[1]@b[q])
        assert max(errors)<1.e-10
        out.append(dict(fractions=frac,full=ref.imag,projected=proj.imag,
                        compressed_generator=hard.imag,max_error=max(errors)))
    return dict(N=N,order=order,seed=6690+N,size=size,rows=out)


if __name__=='__main__':
    print(json.dumps(dict(traces=[trace(n,m) for n in (24,48,96,192)
                                 for m in (72,104)],
                          splits=[splits(n,m) for n in (2,3) for m in (72,104,160)]),
                     indent=2,sort_keys=True))
