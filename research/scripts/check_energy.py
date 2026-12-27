"""Finite Gibbs shell identities. No time dynamics or random samples."""
import json
import numpy as np


def test(eps, order, dt, cutoff):
    m, alpha = 16, 8
    x = np.array([.53, -.31])
    energy = 16.
    # Invert the Laplace transform of the sublevel volume, omitting
    # the common momentum constant. Use symmetry on the Bromwich line.
    h, w = np.polynomial.hermite.hermgauss(order)
    q = .87*h
    w = .87*w*np.exp(h*h)
    t = np.arange(round(cutoff/dt)+1)*dt
    beta = 1.+1j*t
    weights = np.full(len(t), dt/np.pi)
    weights[[0, -1]] *= .5

    def potential(x):
        return .5*x*x+eps*x**4/4

    # Store transforms with insertions 1, F_left, F_right, F_i F_j.
    def transforms(x):
        F = 2*x+eps*x**3-q[:, None]
        out = []
        for b in beta:
            site = w*np.exp(-b*potential(q))
            end = np.exp(-b*(potential(x)+.5*(q[:, None]-x)**2))
            link = np.exp(-.5*b*(q[:, None]-q)**2)
            a = site*end[:, 0]
            v = np.stack([a, a*F[:, 0], a*F[:, 0]**2])
            for _ in range(m-1):
                v = (v@link)*site
            u = v@end[:, 1]
            y = v@(end[:, 1]*F[:, 1])
            out.append([u[0], u[1], y[0], u[2], y[1], v[0]@(end[:, 1]*F[:, 1]**2)])
        return np.array(out)*beta[:, None]**(-alpha-1)

    def jet(tr, E):
        return ((weights*np.exp(beta*E)*beta**np.arange(4)[:, None])@tr).real

    base = transforms(x)
    z = jet(base, energy)
    rho = np.log(z[0, 0])
    tau = z[0, 0]/z[1, 0]
    mean = z[1, 1:3]/z[1, 0]

    def centered(row):
        a = row[1:3]
        return (row[[[3, 4], [4, 5]]]-np.outer(a, mean)-np.outer(mean, a)
                +row[0]*np.outer(mean, mean))/z[1, 0]

    cov = centered(z[1])
    hess = np.diag(2+3*eps*x**2)-centered(z[2])
    dr = tau*(z[2, 1:3]-mean*z[2, 0])/z[1, 0]
    score2 = (alpha-1)/(alpha-2)*z[3, 0]/z[1, 0]
    score = z[2, 0]/z[1, 0]
    assert 0 < score < 1/tau
    assert 0 < score2-score**2 <= score2/(alpha-1)
    assert np.linalg.eigvalsh(hess)[0] >= 1
    assert np.linalg.eigvalsh(cov)[0] > 0

    def at(dx, ds):
        tr = base if not np.any(dx) else transforms(x+dx)
        E = energy
        for _ in range(5):
            a = jet(tr, E)
            E -= (np.log(a[0, 0])-rho-ds)*a[0, 0]/a[1, 0]
        a = jet(tr, E)
        assert abs(np.log(a[0, 0])-rho-ds) < 1.e-12
        return np.r_[E, a[1, 1:3]/a[1, 0], a[0, 0]/a[1, 0]]

    h = .0002
    dif = np.array([(at(v[:2], v[2])-at(-v[:2], -v[2]))/(2*h)
                    for v in h*np.eye(3)])
    error = max(np.max(abs(dif[:2, 0]-mean)), abs(dif[2, 0]-tau),
                np.max(abs(dif[:2, 1:3]-hess)), np.max(abs(dif[2, 1:3]-dr)),
                np.max(abs(dif[:2, 3]-dr)), abs(dif[2, 3]-tau*(1-tau*score)))
    assert error < 1.e-6
    # j=(x_left,-x_right)*(1+.4*(rho-rho0)). Freeze the interior
    # state when differentiating x. At fixed interior the sublevel
    # argument moves by exactly the change in face potential and bonds.
    def force_test(qpair):
        def field(v):
            E = energy+sum(potential(v)-potential(x)+.5*((v-qpair)**2-(x-qpair)**2))
            s = np.log(jet(transforms(v), E)[0, 0])
            return v*np.array([1., -1.])*(1+.4*(s-rho))
        j = x*np.array([1., -1.])
        force = 2*x+eps*x**3-qpair
        div = sum(e@(field(x+h*e)-field(x-h*e))/(2*h) for e in np.eye(2))
        return abs(force@j-div-mean@j-(force-mean)@j*(1-.4/tau))

    e = force_test(np.array([-.27, .24]))
    assert e < 1.e-6
    j = x*np.array([1., -1.])
    return dict(epsilon=eps, order=order, dt=dt, cutoff=cutoff, tau=float(tau),
                force=mean.tolist(), hessian_min=float(np.linalg.eigvalsh(hess)[0]),
                score_variance=float(score2-score**2), derivative_error=float(error),
                divergence_error=float(e), omitted_derivative_rms=float(.4*np.sqrt(j@cov@j)/tau))


if __name__ == '__main__':
    rows = []
    for eps in [.2, .45]:
        a, b = [test(eps, *spec) for spec in [(72, .08, 6.), (112, .04, 9.)]]
        for key in ['tau', 'force', 'hessian_min', 'score_variance', 'omitted_derivative_rms']:
            assert np.max(np.abs(np.array(a[key])-b[key])) < 2.e-6
        rows.extend([a, b])
    print(json.dumps(rows, indent=2))
