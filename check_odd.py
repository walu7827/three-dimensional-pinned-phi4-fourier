"""Finite tests of the covariance replacement, face signs and kinetic norm budget."""
import json
from functools import lru_cache
import numpy as np
from check_return_flux import slab_matrices
from grade_hermite import assemble

norm = np.linalg.norm


def covariance(N, eps, order):
    # One transverse site. Integrate the potential contribution independently.
    z, weights = np.polynomial.hermite.hermgauss(order)
    q = z*np.sqrt(2.)
    weights *= np.exp(-eps*q**4/4)
    rows = [weights*q**j for j in range(7)]
    T = np.exp(-.5*(q[:, None]-q[None, :])**2)

    @lru_cache(None)
    def raw(idx):
        v = rows[idx.count(0)]
        for j in range(1, N):
            v = (v@T)*rows[idx.count(j)]
        return v.sum()

    def moment(*idx):
        return raw(tuple(sorted(idx)))/raw(())

    eye = np.eye(N)
    K0 = eye+np.diff(eye, axis=0).T@np.diff(eye, axis=0)
    cov = np.array([[moment(i, j) for j in range(N)] for i in range(N)])
    H = np.linalg.inv(cov)
    beta = np.array([.41, -.19, .08])
    S = sum(b*(np.eye(N, k=-j)-np.eye(N, k=j)) for j, b in enumerate(beta, 1))

    def residual(mat):
        # All centered tests q_k q_l as well as the constant.
        M = S@mat
        KM = K0@M
        def read(*extra):
            return sum(KM[i, j]*moment(i, j, *extra)
                       +eps*M[i, j]*moment(i, i, i, j, *extra)
                       for i in range(N) for j in range(N))
        mean = read()
        return max([abs(mean)]+[abs(read(i, j)-mean*cov[i, j])
                                for i in range(N) for j in range(i+1)])
    row = np.zeros(N)
    row[:len(beta)+1] = np.diff(np.r_[0., beta, 0.])
    M = np.outer(eye[0], row)-np.outer(eye[-1], row[::-1])
    comm_error = norm(S@K0-K0@S-M-M.T)
    before, after = residual(K0), residual(H)
    assert max(after, comm_error)<1.e-9 and before>1.e-5
    return dict(layers=N, epsilon=eps, order=order, bare=before,
                corrected=after, face_sign_error=comm_error)


def projection(N, top, eps, order):
    T, b, parity, _, degree = slab_matrices(N, top, order, eps, assemble=assemble)
    K, B = (N-1)*T, np.sqrt(N-1)*b
    th = np.diag(parity)
    eig, V = np.linalg.eigh((K+K.T)/2)
    assert min(eig)>-1.e-9
    X = (V*np.sqrt(np.where(eig>1.e-10, eig, 0.)))@V.T
    h = np.linalg.lstsq(X, B, rcond=1.e-10)[0]
    u = np.linalg.solve(K, B)
    # Rotate the negative sign space back to the X coordinates.
    P = (np.eye(len(B))-(2*X@np.linalg.solve(K, X.T)-np.eye(len(B)))@th)/2
    p = np.zeros_like(B)
    j = sum(degree==2)
    p[:j] = np.linalg.solve(K[:j, :j], B[:j])
    w = K@p-B
    pos, neg = [X@np.linalg.solve(K, (w+s*th@w)/2) for s in (1, -1)]
    f = h-X@p
    err = max(norm(P-P.T), norm(P@P-P), norm(P@h-(h-X@u)),
              norm(pos+f-P@f), norm(neg-P@X@p),
              abs(B@(p-u)-h@neg-f@(pos+neg)))
    assert err<1.e-9
    return dict(layers=N, top=top, epsilon=eps, order=order, error=err)


def kinetic(m, a, ell, order):
    # Auxiliary discrete velocities only. Keep two even invariants.
    th = np.pi*(np.arange(m)+.5)/m
    om = np.sqrt(a-2*np.cos(th))
    v = np.sin(th)/om
    weight = 2*v*v*om**2/(a+2-4*np.cos(th))
    q, _ = np.linalg.qr(np.stack([np.ones(m), 1/om], axis=1))
    Ae = np.eye(m)-q@q.T
    Ao = np.diag(1+.15*om)+.35*np.outer(v, v)/m
    psi = np.linalg.solve(Ao, v)
    kappa = v@psi/m
    M = np.diag(v)@np.linalg.solve(Ao, np.diag(v))
    C = np.linalg.cholesky(M)
    R = np.linalg.inv(C.T)
    eig, U = np.linalg.eigh(R.T@Ae@R)
    assert np.max(abs(eig[:2]))<1.e-9 and min(eig[2:])>0.
    k = np.sqrt(eig[2:])
    W = R@U
    # Odd about the slab midpoint. Stabilize hyperbolic functions at large ell.
    def basis(x):
        r = np.sign(ell/2-x)
        d = min(x, ell-x)
        den = -np.expm1(-k*ell)
        l, h = np.exp(-k*d), np.exp(-k*(ell-d))
        return np.r_[np.full(2, 1-2*x/ell), r*(l-h)/den], np.r_[np.full(2, -2/ell), -k*(l+h)/den]
    _, deriv = basis(0.)
    coef = np.linalg.solve(weight[:, None]*W-(M@W)*deriv, weight*.5)
    EL = W@coef
    deficit = .5-EL
    G = weight@deficit/m
    face = 2*(weight@deficit**2)/m
    beta = np.array([.41, -.19, .08])
    test = om*sum(b*np.sin(j*th) for j, b in enumerate(beta, 1))
    cost = bulk = read = flux_err = 0.
    nodes, weights = np.polynomial.legendre.leggauss(order)
    for x, wt in zip(ell*(nodes+1)/2, ell*weights/2):
        val, deriv = basis(x)
        E = W@(coef*val)
        O = -np.linalg.solve(Ao, v*(W@(coef*deriv)))
        flux_err = max(flux_err, abs(v@O/m-G))
        bulk += wt*(E@Ae@E+O@Ao@O)/m
        diff = psi/ell-O
        cost += wt*(E@Ae@E+diff@Ao@diff)/m
        read += wt*test@Ao@O/m
    err = max(flux_err, abs(face+bulk-G), abs(face+cost-kappa/ell+G),
              abs(read-2*(v*test)@EL/m),
              max(0., kappa/ell-G-2*np.mean((v*psi)**2/weight)/ell**2))
    assert err<1.e-9
    return dict(modes=m, a=a, ell=ell, order=order, G=G, kappa=kappa,
                face=face, bulk=bulk, squared_distance=face+cost, error=err)


if __name__=='__main__':
    cov = [covariance(n, e, o) for n, e in [(7, .2), (9, .12)] for o in (96, 128)]
    proj = [projection(n, j, e, o) for n, j, e in [(2, 8, .2), (3, 6, .12)]
            for o in (96, 128)]
    kin = [kinetic(m, a, l, o) for m, a in [(6, 5), (9, 8)] for l in (1, 8, 32, 128)
           for o in (160, 224)]
    change = max(abs(r[k]-s[k]) for r, s in zip(kin[::2], kin[1::2])
                 for k in ('bulk', 'squared_distance'))
    assert change<1.e-9
    print(json.dumps(dict(covariance=cov, projection=proj, auxiliary=kin,
                          kinetic_change=change), indent=2, default=float))
