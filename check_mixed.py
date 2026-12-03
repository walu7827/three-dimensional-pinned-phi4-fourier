"""Projection signs, a discrete boundary inequality and a soluble grade comparison."""
import json
import numpy as np
from check_return_flux import slab_matrices
from grade_hermite import assemble

norm = np.linalg.norm


def face(layers, top, eps, order):
    # A finite reference. In the sqrt(dissipation) coordinates J_F = theta.
    T, b, th, _, grade = slab_matrices(layers, top, order, eps, assemble=assemble)
    K = (layers-1)*T
    B = np.sqrt(layers-1)*b
    d, U = np.linalg.eigh((K+K.T)/2)
    assert min(d)>-1.e-9
    X = (U*np.sqrt(np.where(d>1.e-10, d, 0.)))@U.T
    h = np.linalg.lstsq(X, B, rcond=1.e-10)[0]
    I = np.eye(len(K))
    P = (I-(2*X@np.linalg.solve(K, X.T)-I)*th)/2
    # Any odd quadratic W and positive-parity row dp work for the algebra.
    # Choose W from a quadratic solve to get a nontrivial mixed readout.
    m = int(sum(grade==2))
    w = np.zeros_like(B)
    w[:m] = np.linalg.solve(K[:m, :m], B[:m])
    W = -.5*(w-th*w)
    D = h-X@W
    Y = -K@W-X.T@D
    V = X@np.linalg.solve(K, Y)
    # Test with the normalized higher-grade face part of the reference solve.
    u = np.linalg.solve(K, B)
    Z = X@np.where(grade>=4, u, 0.)
    Z /= norm(Z)
    lhs = (P@(th*D))@Z
    rhs = V@Z
    errors = [norm(Y-th*Y), norm((I-P)@(th*D)+V),
              abs(lhs-rhs), abs((th*D)@Z), norm(P@P-P)]
    # (719) for the full reference at each cut below the last grade.
    for j in range(2, top, 2):
        f = -(K@np.where(grade==j, u, 0.))@np.where(grade==j+2, u, 0.)
        errors.append(abs(f-norm((X@u)[grade>j])**2))
    assert max(errors)<1.e-8
    return dict(layers=layers, top=top, eps=eps, order=order,
                projected=float(lhs), unprojected=float((th*D)@Z),
                max_error=float(max(errors)))


def green(h, seed):
    # Check both a random path jet and the exact quadratic forms on all jets.
    # Variables are R0^{-l} P_l, so the derivative term including factor 2
    # is 2*|z_l|^2+2*z_{l-1}*z_{l+1}.
    i = np.arange(1, h)
    G = np.minimum.outer(i, i)*(h-np.maximum.outer(i, i))/h
    L = 2*np.eye(h-1)-np.eye(h-1,k=1)-np.eye(h-1,k=-1)
    base = norm(G@L-np.eye(h-1))
    jets = np.random.default_rng(seed).normal(size=(h+1, 7))
    A = (jets**2).sum(axis=1)
    chord = (1-i/h)*A[0]+i/h*A[h]
    deriv = 2*A[1:h]+2*(jets[:-2]*jets[2:]).sum(axis=1)
    predicted = G@((jets[:-2]+jets[2:])**2).sum(axis=1)
    err = norm(chord+G@deriv-A[1:h]-predicted)/max(1., norm(predicted))
    # Removing the derivative correction can fail.
    assert max(err, base)<1.e-9 and max(A[1:h]-chord)>0.
    return dict(h=h, seed=seed, green_error=float(base), slack_error=float(err),
                missed_without_derivative=float(max(A[1:h]-chord)))


def birth(m):
    # Rate j from j=4,6,... to j+2. Integrate arrival at x of order <=2m.
    # The transform u=m*exp(-2x) resolves the moving transition at u~1.
    values = []
    for order in (64, 96):
        nodes, weights = np.polynomial.legendre.leggauss(order)
        cuts = [0., 1.]
        while cuts[-1]<m:
            cuts.append(min(m, cuts[-1]*2))
        total = 0.
        for a, b in zip(cuts, cuts[1:]):
            u = (a+b)/2+(b-a)*nodes/2
            p = u/m
            cdf = -np.expm1((m-1)*np.log1p(-p)+np.log1p((m-1)*p))
            total += (b-a)/2*(weights@(cdf/(2*u)))
        values.append(float(total))
    exact = .5*np.sum(1./np.arange(2, m+1))
    assert max(abs(v-exact) for v in values)<1.e-10
    return dict(max_order=2*m, integral=values, harmonic=float(exact))


if __name__=='__main__':
    checks = [face(n, j, e, r) for n,j,e in [(2,8,.2),(3,6,.12)] for r in (96,128)]
    assert all(abs(a['projected']-b['projected'])<1.e-9 for a,b in zip(checks[::2],checks[1::2]))
    print(json.dumps(dict(finite=checks, green=[green(h,5900+h) for h in (8,23,64,97)],
                          auxiliary=[birth(m) for m in (2,16,256,4096,65536)]), indent=2))
