"""Independent finite checks for ROUND75_COMMON. Run with OPENBLAS_NUM_THREADS=1."""
import json
import numpy as np
from check_reverse import stiffness, draw


def finite():
    # Uniform invariant law, reversal swaps signs in each pair. Build reversal
    # symmetry from a symmetric doubly stochastic matrix followed by a flip.
    rng = np.random.default_rng(75001)
    n = 8
    I = np.eye(n)
    J = I[np.arange(n) ^ 1]
    P0 = np.zeros((n, n))
    for _ in range(15):
        perm = I[rng.permutation(n)]
        P0 += (perm+perm.T) @ J / 30
    P0 = .8*I + .19*P0 + .01/n
    assert np.allclose(P0.T, J @ P0 @ J)
    p = .03
    P = (1-p)*P0+p/n
    # m has zero conditional start mean. Its reversed half-sum is e.
    m = rng.standard_normal((n, n))
    m -= (m*P0).sum(1)[:, None]
    m /= np.sqrt(2*(P0*m*m).sum()/n)
    rev = J @ m.T @ J
    q = (m-rev)/2
    e = (m+rev)/2
    F = (1-p)*(P0*e).sum(1)
    one = np.ones((n, n))/n
    v = np.linalg.solve(I-P+one, F)
    dv = v[None, :]-v[:, None]
    net = (1-p)*(P0*(q-dv)**2).sum()/n+p*(dv**2).mean()
    initial = (1-p)*(P0*q*q).sum()/n
    directed = (J@F)@v/n
    D = I-(P+P.T)/2
    sym = (J@F)@np.linalg.solve(D+one, F)/n
    vals, basis = np.linalg.eigh(D+one)
    R = (basis/np.sqrt(vals))@basis.T
    H = (I+R@(P.T-P)@R/2)@J
    eig, vec = np.linalg.eigh(H)
    mass = (vec.T@R@F)**2/n
    assert np.allclose(H.T, H) and abs(eig).min() >= 1-1e-12
    assert mass.sum() <= (1-p)/4
    spec = (mass/eig).sum()
    # A nonzero joint endpoint correction with zero row and column flux.
    a = rng.normal(size=(n, n))
    cycle = (I-one)@a@(I-one)/P0
    dm = m+cycle
    dq = (dm-J@dm.T@J)/2
    assert np.max(abs((1-p)*(P0*dq).sum(1)+F)) < 1e-10
    assert abs(directed-sym) > 1e-6
    errors = [net-initial+2*directed, directed-spec, (P0*cycle*dv).sum()/n]
    # Even static input, independent trial parities, and exact reversible edge cost.
    fc = (F+J@F)/2
    K = (P.T-P)/2
    vc = np.linalg.solve(I-P+one, fc)
    a = (I+J)@F/3
    b = (I-J)@F/5
    def cost(g):
        w = np.linalg.solve(D+one, g)
        edge = ((P+P.T)*(w[:, None]-w[None, :])**2).sum()/(4*n)
        assert abs(edge-g@w/n) < 1e-12
        return edge
    lo = (2*fc@a-a@D@a)/n-cost(K@a)
    hi = b@D@b/n+cost(fc-K@b)
    middle = vc@D@vc/n
    assert lo <= middle <= hi
    errors += [hi-lo-cost(fc-D@a-K@b)-cost(D@b+K@a), middle-fc@vc/n]
    assert max(map(abs, errors)) < 1e-10
    return dict(seed=75001, directed=directed, symmetrized=sym, mass=mass.sum(),
                net=net, initial=initial, even_trial_interval=[lo, middle, hi], residuals=errors)


def slab(n, M, seed, N=32768):
    # Original nonlinear Gibbs, iid rejection. draw returns duplicate pairs.
    rng = np.random.default_rng(seed)
    eps = n**(-.5)
    chol = np.linalg.cholesky(np.linalg.inv(stiffness(n, M)))
    batches, acc, total = [], 0, 0
    for _ in range(N//1024):
        x, _, good, tried = draw(rng, 1024, chol, eps)
        q0, q1 = x[::2, 0], x[::2, M*M]
        a = np.cos(q0)+np.cos(q1)
        batches.append([np.cos(q0).mean(), (np.sin(q1)**2).mean(), a.mean(), (a*a).mean()])
        acc += good
        total += tried
    data = np.asarray(batches)
    r, c = .8, 1/8

    def coeff(row):
        co, si2, a, a2 = row
        de = 1-r*c*c*(a2-a*a)
        do = 1-r*c*c*si2*(1-np.exp(-2))/2
        k = r*c*c*np.exp(-.5)*si2
        f = -r*c*co/(3*np.sqrt(2)*M)
        return np.array([k, f, -(k*f)**2/(de*de*do)])
    out = coeff(data.mean(0))
    leave = np.array([coeff((data.sum(0)-row)/(len(data)-1)) for row in data])
    se = leave.std(0)*np.sqrt(len(data)-1)
    return dict(n=n, M=M, eps=eps, seed=seed, independent=N, proposed=total,
                accepted=acc, p=1-r, c=c, estimates=out.tolist(), jackknife_se=se.tolist())


if __name__ == '__main__':
    print(json.dumps(dict(auxiliary=finite(), static_columns=['k1', 'f1', 'coefficient of u^7'],
                          nonlinear_Gibbs=[slab(3, 3, 75003), slab(5, 3, 75005)]), indent=2))
