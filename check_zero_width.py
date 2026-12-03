"""Finite Gibbs Galerkin checks for (434), (447), (449). No microscopic DC fit."""
import json
from functools import lru_cache
from itertools import combinations_with_replacement
import numpy as np


def gibbs_matrix(order, N, eps):
    # One transverse site. Integrate positions by transfer, momenta exactly.
    x, w = np.polynomial.hermite.hermgauss(order)
    x *= np.sqrt(2.)
    w *= np.exp(-eps*x**4/4)
    bonds = np.exp(-0.5*(x[:, None]-x[None, :])**2)
    weights = [w*x**j for j in range(11)]

    @lru_cache(None)
    def qmoment(a):
        v = weights[a[0]]
        for j in a[1:]:
            v = (v @ bonds)*weights[j]
        return float(v.sum())

    @lru_cache(None)
    def moment(idx):
        m = 1
        for i in range(N, 2*N):
            k = idx.count(i)
            if k % 2:
                return 0.
            for j in range(1, k, 2):
                m *= j
        return m*qmoment(tuple(idx.count(i) for i in range(N)))/qmoment((0,)*N)

    I = np.eye(N)
    K = I+np.diff(I,axis=0).T @ np.diff(I,axis=0)
    Sigma = np.array([[moment((i,j)) for j in range(N)] for i in range(N)])
    H = np.linalg.inv(Sigma)

    # Apply -L to monomials directly, with the nonlinear force for true=True.
    def apply(idx, true):
        for t, i in enumerate(idx):
            rem = idx[:t]+idx[t+1:]
            if i < N:
                yield -1., rem+(i+N,)
                continue
            j = i-N
            for l, value in enumerate((K if true else H)[j]):
                yield value, rem+(l,)
            if true:
                yield eps, rem+(j,j,j)
            if j in (0,N-1):
                yield 1., idx
                if i in rem:
                    k = rem.index(i)
                    yield -rem.count(i), rem[:k]+rem[k+1:]

    def mirror(i):
        return (i//N+1)*N-1-i%N

    def basis(deg):
        for a in combinations_with_replacement(range(2*N),deg):
            b = tuple(sorted(map(mirror,a)))
            if a < b:
                yield [(1.,a),(-1.,b)]

    low = list(basis(2))
    all_b = low+list(basis(4))
    k = len(low)

    def op(b, true):
        return [(c*d,y) for c,a in b for d,y in apply(a,true) if d]

    def inner(a,b):
        return sum(c*d*moment(tuple(sorted(i+j))) for c,i in a for d,j in b)

    def mat(left,right):
        return np.array([[inner(a,b) for b in right] for a in left])

    gram = mat(all_b,all_b)
    T = mat(all_b,[op(a,True) for a in all_b])
    return K, H, Sigma, all_b, k, gram, T, op, mat


def plate(order, N=3, eps=0.3):
    _, _, Sigma, all_b, k, gram, T, op, mat = gibbs_matrix(order, N, eps)
    low = all_b[:k]
    I = np.eye(N)
    # Evaluate the auxiliary form independently by Gaussian pairing.
    cov = np.block([[Sigma,np.zeros_like(I)],[np.zeros_like(I),I]])

    def wick(a):
        if not a:
            return 1.
        return sum(cov[a[0],a[t]]*wick(a[1:t]+a[t+1:]) for t in range(1,len(a)))

    gauss = np.array([[sum(c*d*wick(i+j) for c,i in a for d,j in op(b,False))
                       for b in low] for a in low])
    form_err = float(abs(T[:k,:k]-gauss).max())
    U = np.linalg.inv(np.linalg.cholesky(gram))
    T = U @ T @ U.T
    # Use a position fourth power difference orthogonalized against quadratics.
    y = U @ mat(all_b,[[(1.,(0,)*4),(-1.,(N-1,)*4)]])
    y = y[k:,0]
    y /= np.linalg.norm(y)
    A,B,C,D = T[:k,:k],T[:k,k:],T[k:,:k],T[k:,k:]
    R = np.linalg.inv(A)
    S = D-C @ R @ B
    W = np.eye(len(y))+(R @ B).T @ (R @ B)
    L = np.linalg.norm(R,2)
    rhs = np.r_[np.zeros(k),y]
    rows = []
    for a in (0.,1.e-2,1.e-4,1.e-6):
        z = a/L
        full = float(rhs @ np.linalg.solve(T+z*np.eye(len(T)),rhs))
        exact = D+z*np.eye(len(y))-C @ np.linalg.solve(A+z*np.eye(k),B)
        err = abs(full-y @ np.linalg.solve(exact,y))
        static = float(y @ np.linalg.solve(S+z*W,y))
        delta = 2*np.sqrt(a)+a
        bound = float(delta*np.sqrt(full*static/(1-delta)))
        assert err < 1e-10 and abs(static-full) <= bound+1e-10
        rows.append(dict(a=a,z=float(z),full=full,static=static,
                         exact_error=float(err),comparison_bound=bound))
    if order >= 64:
        assert form_err < 1e-9
    return dict(N=N,M=1,epsilon=eps,order=order,quadratic=k,total=len(T),
                quadratic_form_error=form_err,rows=rows)


def dark(N, order):
    # Actual positional covariance from the transfer operator on a single path.
    eps = (N-1)**(-0.5)
    x, w = np.polynomial.hermite.hermgauss(order)
    x *= np.sqrt(2.)
    edge = np.sqrt(w*np.exp(-eps*x**4/4))
    U = np.outer(edge,edge)*np.exp(-0.5*(x[:,None]-x[None,:])**2)
    right = [edge]
    for _ in range(N-1):
        right.append(U @ right[-1])
    Z = edge @ right[-1]
    sigma = np.empty((N,N))
    for i in range(N):
        left = right[i]*x
        for j in range(i,N):
            sigma[i,j] = sigma[j,i] = left @ (x*right[N-1-j])/Z
            left = left @ U
    lam, V = np.linalg.eigh(np.linalg.inv(sigma))
    assert np.max(abs(V[::-1]-V*(-1.)**np.arange(N))) < 1e-9
    rot = np.array([[0.,1.],[-1.,0.]])
    pairs = [(i,j) for i in range(N) for j in range(i+1,N) if (j-i)%2]
    size = 4*len(pairs)
    K = np.zeros((size,size))
    B = np.zeros((4*N,size))
    for r,(i,j) in enumerate(pairs):
        sl = slice(4*r,4*r+4)
        K[sl,sl] = (np.sqrt(lam[i])*np.kron(rot,np.eye(2))+
                    np.sqrt(lam[j])*np.kron(np.eye(2),rot))
        for f,end in enumerate((0,N-1)):
            for a in range(2):
                B[2*(f*N+j)+a,4*r+2+a] = V[end,i]
                B[2*(f*N+i)+a,4*r+2*a+1] = V[end,j]
    # Find real polar rotation and low spectral projector by a symmetric solve.
    t, O = np.linalg.eigh(-K @ K)
    low = O[:,t<N**-2]
    polar = K @ (O / np.sqrt(t)) @ O.T
    constraints = np.vstack((low.T,B,B @ polar))
    _, sv, vt = np.linalg.svd(constraints,full_matrices=True)
    rank = int(sum(sv>1e-9))
    basis = vt[rank:].T
    invariance = float(np.linalg.norm(constraints @ polar @ basis,2))
    least = float(np.linalg.svd(basis.T @ K @ basis,compute_uv=False)[-1])
    assert invariance < 1e-8 and least >= 1/N-1e-10
    return dict(N=N,M=1,order=order,epsilon=eps,total=size,slow=low.shape[1],
                retained=rank,eliminated=size-rank,polar_residual=invariance,
                gaussian_min_singular_times_N=least*N)


def lossless(b):
    T = np.array([[0.,-1.,b],[1.,0.,0.],[-b,0.,1.]])
    z = b**-2
    full = np.linalg.inv(T+z*np.eye(3))[-1,-1]
    assert abs(full-1/(1+z+z*b*b/(1+z*z))) < 1e-12
    return dict(b=b,z=z,full=float(full),static=1/(1+z*(1+b*b)),omit=1/(1+z))


if __name__ == '__main__':
    print(json.dumps(dict(plates=[plate(k) for k in (24,48,96,128)],
                          dark_tests=[dark(n,k) for n in (10,16,24) for k in (64,128)],
                          mass_test=[lossless(b) for b in (2,10,100,1000)]),indent=2))
