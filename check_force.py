"""Frozen nonlinear trajectories and boundary Gramians for ROUND81_FORCE."""
import json
import numpy as np


def stiffness(n, M):
    def path(m, periodic):
        d = np.eye(m)-np.roll(np.eye(m), -1, axis=0)
        if not periodic:
            d = d[:-1]
        return d.T@d

    a = path(M, True)
    return np.kron(np.eye(n+1)+path(n+1, False), np.eye(M*M))+np.kron(
        np.eye(n+1), np.kron(a, np.eye(M))+np.kron(np.eye(M), a))


def case(n, M, seed):
    rng = np.random.default_rng(seed)
    K = stiffness(n, M)
    eps = .5/np.sqrt(n)
    # Independent exact Gibbs starts by rejection from the harmonic law.
    B = np.linalg.inv(np.linalg.cholesky(K).T)
    for attempt in range(1, 100000):
        q = B@rng.standard_normal(len(K))
        if np.log(rng.random()) < -eps*np.sum(q**4)/4:
            break
    else:
        raise RuntimeError("rejection limit")
    m, b = (n-1)*M*M, M*M
    I = slice(b, -b)
    p = rng.standard_normal(m)
    H = K[I, I]
    force = H@q[I]-K[I]@q
    J = np.kron([[0., 1.], [-1., 0.]], np.eye(m))
    sel = np.r_[0:b, m-b:m]

    def trajectory(T, steps, coupling):
        h = T/steps
        gram = np.zeros_like(J)
        err = []
        for sign in [-1, 1]:
            dt = sign*h
            y, v = q[I].copy(), p.copy()
            D = np.eye(2*m)

            def kick(t):
                v[:] += t*(force-H@y-coupling*y**3)
                D[m:] -= t*(H@D[:m]+(3*coupling*y*y)[:, None]*D[:m])

            def energy():
                return (v@v+y@H@y)/2+coupling*np.sum(y**4)/4-force@y

            E = energy()
            for k in range(steps+1):
                # Last m columns of the inverse tangent by symplecticity.
                X = (-J@D[:m].T)[:, sel]
                weight = np.cos(np.pi*k/(2*steps))**4
                gram += h*(.5 if k in [0, steps] else 1.)*weight*(X@X.T)
                if k in [0, steps//2, steps]:
                    err.append(abs(energy()-E)/(1+abs(E)))
                    assert np.linalg.norm(D@X-np.eye(2*m)[:, m+sel]) < 1.e-10
                if k < steps:
                    kick(dt/2)
                    y += dt*v
                    D[:m] += dt*D[m:]
                    kick(dt/2)
        return gram, float(max(err))

    out = []
    for T in [1., 2., 4.]:
        gs, errors = zip(*(trajectory(T, int(T*s), eps) for s in (24, 48, 96)))
        s = np.linalg.eigvalsh(gs[-1])
        assert min(s) > -1.e-12
        norm = lambda a: np.linalg.norm(a, 2)
        diff = [norm(a-b0) for a, b0 in zip(gs, gs[1:])]
        assert 3.8 < diff[0]/diff[1] < 4.2
        harmonic, _ = trajectory(T, int(T*96), 0.)
        out.append(dict(T=T, counts_above_point_one=[int(sum(np.linalg.eigvalsh(a)>.1))
                                                     for a in gs],
                        top=float(s[-1]), trace=float(sum(s)), step_errors=diff,
                        relative_energy_check=errors,
                        harmonic_difference=float(norm(gs[-1]-harmonic))))
    return dict(n=n, M=M, epsilon=float(eps), seed=seed, draws=attempt,
                tangent_dimension=2*m, rows=out)


if __name__ == '__main__':
    print(json.dumps([case(8, 2, 8101), case(12, 3, 8102)], indent=2))
