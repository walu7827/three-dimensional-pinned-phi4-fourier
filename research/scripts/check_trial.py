"""Finite arithmetic checks for ROUND76_TRIAL. Run with single-thread BLAS."""
import json
import numpy as np
from check_return_flux import slab_matrices
from grade_hermite import assemble

solve = np.linalg.solve
norm = np.linalg.norm


def check(T, B, J, m, lift, a, b, beta, edges=None):
    # Euclidean orthonormal coordinates. The first m span the retained input.
    H, D = T@J, (T+T.T)/2
    eye = np.eye(len(B))
    i, j = eye[:, :m], eye[:, m:]
    Y = J@(i+j@lift)
    M, R, f = Y.T@H@Y, j.T@H@Y, Y.T@B
    W = j-i@J[:m, :m]@Y.T@j
    V = j-Y@solve(M, R.T)
    S = j.T@H@j-R@solve(M, R.T)
    r = -R@solve(M, f)
    lam, U = np.linalg.eigh(S)
    mask = (abs(lam) > a) & (abs(lam) < b)
    assert mask.any() and not mask.all()
    I = U[:, mask]
    VI = V@I
    ri = I.T@r
    out = U[:, ~mask]
    trial = Y@solve(M, f)+V@out@((out.T@r)/lam[~mask])
    h = B-H@trial
    x = solve(H, B)
    d = x-trial
    gap = ri@(ri/lam[mask])
    E = VI.T@(D+a*eye)@VI
    N = I.T@W.T@J@VI
    SN = lam[mask, None]*N
    ev, vec = np.linalg.eigh(E)
    errors = []

    def eq(y):
        errors.append(float(norm(y)))

    for y in (H-H.T, H@V-W@S, V.T@W-np.eye(len(r)), V.T@B-r,
              h-W@I@ri, d-VI@(ri/lam[mask]), trial@h, B@d-gap,
              E-(SN+SN.T)/2-a*VI.T@VI):
        eq(y)
    costs = {}
    e, o = (J@trial+trial)/2, (J@trial-trial)/2
    skew = T-D
    for s in [1, -1]:
        t = (s*h+J@h)/2
        g = VI.T@t
        eq(g-(s*ri+N.T@ri)/2)
        eq(s*gap-2*d@t+d@D@d)
        full = t@solve(D, t)
        limited = g@solve(E, g)
        if s == 1:
            residual = B-skew@o
            eq(o@D@o+residual@solve(D, residual)-B@trial-full)
        else:
            residual = skew@e
            eq(B@trial-2*B@e+e@D@e+residual@solve(D, residual)-full)
        eq(max(0., limited-full, s*gap-limited-a*(d@d)))
        fees = []
        for group in [ev < beta, ev >= beta]:
            Z = vec[:, group]
            y = Z@((Z.T@g)/ev[group])
            fee = g@y
            fees.append(float(fee))
            eq(Z.T@(E@y-g))
            if edges is not None:
                # Columns are orthonormal under uniform probability.
                basis, P, k = edges
                w = basis@VI@y
                flow = w[:, None]-w[None, :]
                c = (P+P.T)/(2*len(P))
                F = k*len(P)*(c*flow).sum(axis=1)+a*w
                eq(Z.T@(VI.T@basis.T@F/len(P)-g))
                eq(k*(c*flow**2).sum()/2+a*w@w/len(P)-fee)
        eq(sum(fees)-limited)
        costs[str(s)] = [float(full), float(limited), *fees]
    assert max(errors) < 2.e-9, max(errors)
    return dict(size=len(B), top=int(m), cut=[a, b, beta],
                window=[int(sum(lam[mask] > 0)), int(sum(lam[mask] < 0))],
                slow=int(sum(ev < beta)), actual=float(.5-B@x),
                trial=float(.5-B@trial), signed=float(gap),
                penalty=float(a*d@d), costs=costs, error=max(errors))


def slab(layers, top, order):
    T, B, signs, _, grades = slab_matrices(layers, top, order, assemble=assemble)
    n = layers-1
    T = n*T+.012*np.eye(len(T))
    B = np.sqrt(n)*B
    m = sum(grades == 2)
    # Diagnostic finite lift using fourth-degree columns. No full inverse here.
    l = sum(grades <= 4)
    cols = T[:, m:l]
    lift = np.zeros((len(B)-m, m))
    lift[:l-m] = -solve(cols.T@cols+.04*np.eye(l-m), cols.T@T[:, :m])
    result = check(T, B, np.diag(signs), m, lift, .015, 4., 1.7)
    return dict(layers=layers, transverse=1, eps=.2, degree=top,
                quadrature=order, **result)


def graph():
    rng = np.random.default_rng(76001)
    n, k = 16, 3.
    eye = np.eye(n)
    J = eye[np.arange(n) ^ 1]
    P = .32*eye+.02/n
    for _ in range(10):
        v = eye[rng.permutation(n)]
        P += .033*(v+v.T)@J
    even = (eye[::2]+eye[1::2]).T/np.sqrt(2)
    odd = (eye[::2]-eye[1::2]).T/np.sqrt(2)
    even = even@np.linalg.qr(np.column_stack((np.ones(n//2), np.eye(n//2))))[0][:, 1:]
    U = np.column_stack((even[:, 0], odd, even[:, 1:]))
    B = np.eye(n-1)[0]
    return check(k*U.T@(eye-P)@U, B, U.T@J@U, 2,
                 rng.normal(size=(n-3, 2))*.09, .05, 2.45, 2.,
                 (np.sqrt(n)*U, P, k))


def obstruction():
    rows = []
    for eps in [1.e-2, 1.e-4, 1.e-6]:
        J = np.diag([1., -1.])
        T = np.array([[1., -eps], [eps, eps**2]])
        B = np.array([.5, 0.])
        x = solve(T@J, B)
        assert abs(B@x-.125) < 1.e-12
        rows.append([eps, norm(B-T@B), .5-B@B, .5-B@x])
    return rows


def conditional(order):
    # Two layers, one transverse site. Condition on the right position.
    # Only filter the left position. Integrating out momenta is exact.
    from numpy.polynomial import Polynomial as Poly
    grid, weight = np.polynomial.hermite.hermgauss(order)
    grid *= np.sqrt(2.)
    logw = np.log(weight)-.05*grid**4
    logmu = np.add.outer(logw, logw)-.5*np.subtract.outer(grid, grid)**2
    cond = np.exp(logmu-logmu.max(axis=0))
    cond /= cond.sum(axis=0)
    mu = np.exp(logmu-logmu.max())
    mu /= mu.sum()
    marg = mu.sum(axis=0)
    w = grid[:, None]**2-grid[None, :]**2
    avg = (cond*w).sum(axis=0)
    rows = []
    for h in [4, 8, 16, 32]:
        R = 8*h*(1+np.sqrt(.2*h))
        c, b = (R+1)/(R-1), 2/(R-1)
        den = np.cosh(h*np.arccosh(c))
        wh = np.zeros_like(mu)
        err = np.zeros_like(mu)
        for j, y in enumerate(grid):
            drift = Poly([-y, 2., 0., .2])
            f = Poly([-y*y, 0., 1.])

            def div(v):
                return drift*v-v.deriv()

            # D^* v_i = T_i(c) f - T_i(c-bN) f.
            prev, cur = Poly([0.]), b*f.deriv()
            for i in range(1, h):
                Ti = np.cosh(i*np.arccosh(c))
                prev, cur = cur, (2*c*cur-prev+
                                  2*b*(Ti*f-div(cur)).deriv())
            v = cur/den
            wh[:, j] = (f-div(v))(grid)
            err[:, j] = (2*grid)*v(grid)-w[:, j]*(w[:, j]-wh[:, j])
        drift = norm(np.sqrt(marg)*((cond*wh).sum(axis=0)-avg))
        weak = abs((err*mu).sum())
        rows.append([h, float(np.sqrt((mu*(wh-avg)**2).sum())),
                     float(drift), float(weak)])
    return rows


if __name__ == '__main__':
    cases = [slab(n, top, q) for n, top in [(2, 8), (3, 6)] for q in (96, 128)]
    changes = []
    for x, y in zip(cases[::2], cases[1::2], strict=True):
        for key in ['actual', 'trial', 'signed', 'penalty', 'window', 'slow']:
            changes.append(norm(np.subtract(x[key], y[key])))
        for s in ['1', '-1']:
            changes.append(norm(np.subtract(x['costs'][s], y['costs'][s])))
    assert max(changes) < 2.e-9
    cond = [conditional(q) for q in (96, 128)]
    assert np.max(abs(np.subtract(*cond))) < 2.e-8
    assert np.max(np.asarray(cond)[:, :, 2:]) < 2.e-8
    print(json.dumps(dict(conditional_96_128=cond, cost_order=['full', 'restricted', 'slow', 'fast'],
                          graph=graph(), slabs=cases, quadrature_change=max(changes),
                          obstruction=obstruction()), indent=2, allow_nan=False))
