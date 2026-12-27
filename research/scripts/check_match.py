"""Small exact-model Gibbs compressions for ROUND79_MATCH (floating point)."""
from itertools import combinations_with_replacement as cwr
import json
import numpy as np
from grade_hermite import assemble

norm, solve, svd = np.linalg.norm, np.linalg.solve, np.linalg.svd


def split(a):
    u, s, _ = svd(a, full_matrices=True)
    r = sum(s > 1.e-9)
    assert r == sum(s > 1.e-8) == sum(s > 1.e-10)
    return u[:, :r], u[:, r:]


def root(a):
    s, u = np.linalg.eigh(a)
    assert min(s) > .99999999
    return (u*np.sqrt(s))@u.T


def case(N, D, order, eps):
    def mirror(t):
        return tuple(sorted(i//N*N+N-1-i%N for i in t))

    def grade(t):
        return t.count(N)+t.count(2*N-1)

    ts = [t for m in range(2, D+5, 2) for t in cwr(range(2*N), m)
          if t < mirror(t) and (m <= D or not grade(t))]
    k = sum(len(t) == 2 for t in ts)
    K = np.eye(N)+np.diff(np.eye(N), axis=0).T@np.diff(np.eye(N), axis=0)
    T, A, O = assemble(N, D+4, order, eps, K,
                       [[(1., t), (-1., mirror(t))] for t in ts], k)
    d = np.pad(-O[:, ts.index((1, N))], (0, len(ts)-k))
    num = np.array(list(map(grade, ts)))
    even = np.array([sum(N < i < 2*N-1 for i in t) % 2 == 0 for t in ts])
    low = np.array([len(t) <= D for t in ts])
    errors = []

    def eq(v):
        errors.append(float(norm(v)))

    eq((T+T.T)/2-np.diag(num))
    I = np.eye(len(T))
    e, o = I[:, (num == 0) & even & low], I[:, (num == 0) & ~even & low]
    H = (T.T-T)/2*(num[:, None] == 0)*(num == 0)
    old = o.T@H@e
    old_null = [split(a)[1].shape[1] for a in (old.T, old)]
    # Keep low vectors exactly. Add only orthogonal increments.
    inc = split(H@e-o@old)[0]
    O1 = np.c_[o, inc]
    W = O1@split(O1.T@H@e)[1]
    E = np.c_[e, split(H@W)[0]]
    B = O1.T@H@E
    eq(split(B)[1].shape[1])
    null = split(B.T)[1]
    expected = sum(m//2 for h in range(D//4+1)
                   for m in range(2, D-4*h+1, 2))
    eq(null.shape[1]-expected)
    eq(H@E@null)
    P = I[:, (num == 1) & even]
    Q = I[:, (num == 1) & ~even]
    J = np.c_[P, Q]
    V = I[:, num >= 2]
    U = np.c_[E, O1, J, V]
    eq(U.T@U-np.eye(U.shape[1]))
    T0, A0 = U.T@T@U, U.T@A
    Z, B2 = V.T@T@V, -V.T@T@J
    M = J.T@T@J+B2.T@solve(Z, B2)
    F = B2.T@V.T@A
    r = P.shape[1]
    C, L = -P.T@T@E, -Q.T@T@O1
    Dp, Dm, K = root(M[:r, :r]), root(M[r:, r:]), M[r:, :r]
    R = np.c_[C.T, -B.T]
    X = np.block([[Dp, np.zeros((r, len(B)))], [solve(Dm, K), solve(Dm, L)]])
    S, N1 = split(X@split(R.T)[1])
    Y = np.linalg.lstsq(np.r_[X, R], np.r_[S, np.zeros((len(R), S.shape[1]))],
                       rcond=1.e-12)[0][r:]
    H1 = np.linalg.lstsq(R.T, X.T@N1, rcond=1.e-12)[0]
    eq(R.T@H1-X.T@N1)
    f = np.r_[solve(Dp, F[:r]), np.zeros(Q.shape[1])]
    fd = np.r_[solve(Dp, P.T@d), np.zeros(Q.shape[1])]
    eq(S.T@(f-fd))
    # Exercise all four error rows with a deterministic imperfect trial.
    t = np.cos(1.+np.arange(len(A0)))/np.sqrt(len(A0))
    err = U@(T0@t-A0)
    fF = np.linalg.lstsq(np.r_[C, B], np.r_[F[:r]-P.T@d, np.zeros(len(B))],
                          rcond=1.e-12)[0]
    eq(B@fF)
    eq(C@fF-F[:r]+P.T@d)
    q = 2*E.T@U@t-fF
    z = np.r_[-2*P.T@U@t, 2*O1.T@U@t]
    kt = np.r_[Dp@z[:r], 2*Dm@Q.T@U@t]
    e1 = -2*J.T@err+2*B2.T@solve(Z, V.T@err)
    eq(R@z+2*E.T@err)
    eq(X@z-kt-np.r_[np.zeros(r), solve(Dm, e1[r:])])
    eq(X.T@(fd-kt)-R.T@q-np.r_[-e1[:r], -2*O1.T@err])
    eq(4*(.5-A0@t)-fd@kt+2*fF@E.T@err+2*A@err)
    eq(S.T@(fd-kt)+(S[:r].T@solve(Dp, e1[:r]))+2*Y.T@O1.T@err)
    eq(N1.T@kt+2*H1.T@E.T@err+N1[r:].T@solve(Dm, e1[r:]))
    values = []
    lam = .025
    for a, b in [(0., lam), (0., 0.), (lam, lam), (lam, 0.)]:
        T1 = T0+np.diag(np.repeat([a, b, 0.], [E.shape[1], len(B), len(F)+V.shape[1]]))
        v = np.linalg.lstsq(T1, A0, rcond=1.e-12)[0]
        eq(T1@v-A0)
        g = .5-A0@v
        values.append(float(g))
        q, y, j = 2*E.T@U@v, 2*O1.T@U@v, -2*P.T@U@v
        z = np.r_[j, y]
        k0 = X@z
        eq(R@z-a*q)
        eq(X.T@(f-k0)-R.T@q-b*np.r_[np.zeros(r), y])
        eq(4*g-f@k0)
        eq(S.T@(f-k0)-b*Y.T@y)
        eq(N1.T@k0-a*H1.T@q)
        if not a+b:
            eq(k0-S@(S.T@f))
        if a*b:
            # Use the regularized solution as an imperfect zero-width trial.
            # Split in both spaces at a fixed diagnostic singular value.
            gains = []
            for basis, lift, err in [(S, Y, f-k0), (N1, H1, -k0)]:
                _, s, vt = svd(lift, full_matrices=False)
                high = basis@vt[s > .1].T
                gains.append(float((high.T@f)@(high.T@err)/4))
            rem = values[1]-g-sum(gains)
            assert abs(4*rem) <= .1*norm(f)*lam*norm(np.r_[q, y])+1.e-9
    assert min(values[1:3]) >= values[0]-1.e-9 and max(values[1:3]) <= values[3]+1.e-9
    assert max(errors) < 1.e-7, max(errors)
    return dict(layers=N, degree=D, order=order, epsilon=eps, old_null=old_null,
                new_null=[expected, 0], added=[W.shape[1], inc.shape[1]],
                lower_dc_positive_upper=values, signed_above_point_one=gains,
                remainder=float(rem), max_error=max(errors))


if __name__ == '__main__':
    print(json.dumps([case(n, d, order, .2) for n, d in [(3, 4), (3, 6), (4, 4)]
                      for order in [96, 144]], indent=2))
