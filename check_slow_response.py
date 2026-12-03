"""Finite checks for (555), (565), (568), (569). No time or volume extrapolation."""
from itertools import product
import json
import numpy as np
from check_zero_width import gibbs_matrix


def fiber(shape, seed):
    grid = np.indices(shape).reshape(3, -1).T
    size = len(grid)
    omega = np.sqrt(7 - 2*np.cos(2*np.pi*grid/shape).sum(1))
    def idx(k):
        return np.ravel_multi_index((k % shape).T, shape)
    rng = np.random.default_rng(seed)
    f = rng.normal(size=size) + 1j*rng.normal(size=size)
    base = np.indices((size,)*3).reshape(3, -1).T
    rows = []
    for p1 in range(shape[0]):
        p = np.array([p1, 0, 0])
        rev = idx(p-grid)
        legs = np.column_stack([base, idx(p-grid[base].sum(1))])
        w = omega[legs]
        # Enumerate the four possible spectator positions and all polarizations.
        for time in (0., .73, 2.1):
            same, total = 0j, 0j
            for signs in product((-1, 1), repeat=4):
                arg = np.where(np.array(signs)>0, legs, rev[legs])
                terms = np.array(signs)*w*f[arg]
                factor = (24/256)*np.exp(1j*time*(w*signs).sum(1))/np.prod(w*w, axis=1)
                same += np.mean(factor*np.sum(abs(terms)**2, axis=1))
                total += np.mean(factor*abs(terms.sum(1))**2)
            # (555) instead uses the cube of the one-leg position kernel.
            kernel = np.fft.ifftn((np.cos(time*omega)/omega**2).reshape(shape))
            h = np.fft.fftn(kernel**3).ravel()
            sym = 3*(h*np.exp(-1j*time*omega[rev])+h[rev]*np.exp(1j*time*omega))
            err = abs(same-np.mean(abs(f)**2*sym))
            assert err < 2e-12
            if not p1:
                assert abs(total.imag) < 2e-12
            rows.append(dict(p1=p1, time=time, diagonal_error=float(err),
                             full=[float(total.real),float(total.imag)],
                             cross_abs=float(abs(total-same))))
    return dict(shape=shape, seed=seed, cases=rows)


def slab(nlayers, order, eps=.2):
    N = nlayers
    _, _, _, basis, k, gram, T, _, mat = gibbs_matrix(order, N, eps)
    U = np.linalg.inv(np.linalg.cholesky(gram))
    T = U@T@U.T
    b = (U@mat(basis,[[(.5,(N,N)),(-.5,(2*N-1,2*N-1))]]))[:,0]
    assert np.linalg.norm(b[k:]) < 1e-11
    b[k:] = 0.
    par = np.array([(-1)**sum(i>=N for i in pair[0][1]) for pair in basis])
    A,B,C,D = T[:k,:k],T[:k,k:],T[k:,:k],T[k:,k:]
    Rb = np.linalg.solve(A,b[:k])
    RB = np.linalg.solve(A,B)
    y,S = C@Rb,D-C@RB
    G2 = .5-b[:k]@Rb
    eye = np.eye(len(T))
    Q = eye.copy()
    Q[:k,:k] = 0.
    rows = []
    for s in (0.,1e-4,.01,.3):
        r = np.linalg.solve(T+s*eye,b)
        w = np.linalg.solve(T+s*Q,b)
        v = np.linalg.solve(S+s*np.eye(len(y)),y)
        G,Ghigh = .5-b@r,.5-b@w
        direct_derivative = b@np.linalg.solve(T+s*Q,Q@w)
        signed = v@(par[k:]*v)
        errors = [abs(G-Ghigh-s*np.linalg.solve(T.T+s*eye,b)[:k]@w[:k]),
                  abs(Ghigh-G2+(par[k:]*y)@v),abs(signed-direct_derivative),
                  np.linalg.norm(w-np.r_[Rb+RB@v,-v])]
        assert max(errors)<2e-9
        rows.append(dict(s=s, original=float(G), high_only=float(Ghigh),
                         signed=float(signed), unsigned=float(v@v),
                         errors=list(map(float,errors))))
    return dict(N=N,M=1,epsilon=eps,order=order,dimension=len(T),quadratic=k,
                quadratic_only=float(G2),cases=rows)


if __name__ == '__main__':
    print(json.dumps(dict(fibers=[fiber((4,3,2),42),fiber((5,2,2),43)],
                          slabs=[slab(N,m) for N in (4,5) for m in (96,128)]),indent=2))
