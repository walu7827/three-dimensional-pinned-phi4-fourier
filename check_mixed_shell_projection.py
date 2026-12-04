"""True four-layer position Gibbs quadrature. Momenta have independent exact Hermite sectors.
Checks the full conditional projection on all position spectators through degree six.
Only a static finite-board test. The projected dynamics is not used here."""
import json
from functools import lru_cache
import numpy as np
from check_layer_momentum_return import powers


def calc(e, order):
    x, w = np.polynomial.hermite.hermgauss(order)
    x *= np.sqrt(2.)
    w *= np.exp(-e*x**4/4)
    link = np.exp(-.5*(x[:, None]-x[None, :])**2)
    cell = (x[None, :]**np.arange(13)[:, None]*w) @ link
    wt = w*cell[0]
    pi = wt[:, None]*link*wt
    pi /= pi.sum()
    cell /= cell[:1].copy()
    q = powers(4, 6)
    idx = {a: i for i, a in enumerate(q)}
    degree = np.array(list(map(sum, q)))

    def cond(a):
        i, j, k, l = a
        return (cell[i]*x**j)[:, None]*(cell[l]*x**k)

    @lru_cache(None)
    def mean(a):
        return 0. if sum(a) % 2 else float((pi*cond(a)).sum())

    G = np.array([[mean(tuple(i+j for i, j in zip(a, b))) for b in q] for a in q])
    ch = np.linalg.cholesky(G)
    C = np.linalg.inv(ch).T
    Z = np.stack([cond(a).ravel() for a in q], axis=1) @ C
    WZ = np.sqrt(pi.ravel())[:, None]*Z
    # Hartree self-consistency at individual sites on this same free path
    K = np.diag([2., 3., 3., 2.]) - np.diag(np.ones(3), 1) - np.diag(np.ones(3), -1)
    c = np.diag(np.linalg.inv(K))
    for _ in range(200):
        nxt = np.diag(np.linalg.inv(K+3*e*np.diag(c)))
        if np.max(abs(nxt-c)) < 2e-15:
            break
        c = (nxt+c)*.5
    kh = K+3*e*np.diag(c)
    reg = -np.linalg.solve(kh[np.ix_([0, 3], [0, 3])], kh[np.ix_([0, 3], [1, 2])])
    assert abs(reg[0, 1])+abs(reg[1, 0]) < 1e-14
    def op(A):
        return float(np.linalg.norm(A, 2))
    rows = []
    for k in range(1, 7):
        h = np.flatnonzero(degree == k)
        sub = np.zeros((len(q), len(q)))
        for t in h:
            a, b, u, v = q[t]
            sub[idx[0, a+b, u+v, 0], t] = reg[0, 0]**a*reg[1, 1]**v
        # In true orthonormal coordinates, subtract all lower grades from the substituted top.
        Q = (ch.T @ sub @ C)[np.ix_(h, h)]
        F = WZ[:, h]
        M = F.T @ F
        err2 = M - M @ Q - Q.T @ M + Q.T @ Q
        err = np.sqrt(max(0., np.linalg.eigvalsh((err2+err2.T)*.5)[-1]))
        assert op(Q@Q-Q) < 1.e-11
        if not e:
            assert err < 4.e-7
        rows.append(dict(position_degree=k, conditional_minus_harmonic_top=float(err),
                         conditional_vs_exterior=float(op(F@(np.eye(len(h))-Q)))))
    return dict(epsilon=e, quadrature_nodes=order, hartree_regression=reg[0,0], rows=rows)


if __name__ == '__main__':
    results = [calc(e, m) for e, m in [(0., 68), (.025, 64), (.05, 64), (.1, 64), (.2, 80), (.2, 100)]]
    assert max(abs(x['conditional_minus_harmonic_top']-y['conditional_minus_harmonic_top'])
               for x,y in zip(results[-2]['rows'], results[-1]['rows'])) < 3e-7
    print(json.dumps(results, indent=2))
