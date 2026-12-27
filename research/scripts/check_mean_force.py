"""ROUND77. Independent nonlinear slab draws, paired thermal step refinements.
The separate mean-force trajectories check an auxiliary deterministic identity.
"""
import json
import numpy as np
from check_reverse import draw, stiffness


def stats(x):
    return [float(x.mean()), float(x.std(ddof=1)/np.sqrt(len(x)))]


def rms(x):
    return float(np.sqrt(np.mean(x*x)))


def conditional(eps, order):
    # q_o given q_b=a has potential x^2+eps*x^4/4-a*x, unit pinning and bond.
    r, wt = np.polynomial.hermite.hermgauss(order)
    logw = np.log(wt)-eps*r**4/4

    def ev(a):
        val = logw+a[..., None]*r
        wt = np.exp(val-val.max(axis=-1, keepdims=True))
        wt /= wt.sum(axis=-1, keepdims=True)
        mean = wt@r
        return mean, wt@(r*r)-mean**2
    return ev


def thermal(q0, p0, K, eps, ev, rng, steps, t=3., z=.08):
    # h_t=J int_0^t exp(-z r) P_r A dr / sqrt(n).
    # f=p_{left inner}q_{left inner}-p_{right inner}q_{right inner}.
    n = len(K)-1
    sgn = np.array([1., -1.])
    a, p = q0[:, [1, -2]], -p0[:, [1, -2]]
    mean, _ = ev(a)
    force = (q0@K+eps*q0**3)[:, [1, -2]]
    fluct = q0[:, [0, -1]]-mean
    f = (a*p)@sgn
    Hf = (p*p-a*(force+fluct))@sgn
    etaD = (fluct*a)@sgn
    source = lambda P: (P[:, [0, -1]]**2)@sgn/(2*np.sqrt(n))

    def step(q, p, h, noise):
        p -= h/2*(q@K+eps*q**3)
        q += h/2*p
        p[:, [0, -1]] = (np.exp(-h)*p[:, [0, -1]]
                          +np.sqrt(-np.expm1(-2*h))*noise)
        q += h/2*p
        p -= h/2*(q@K+eps*q**3)

    states = [(q0.copy(), p0.copy(), np.zeros(len(q0))) for _ in range(2)]
    # A second estimator uses stationarity to move the source to the final
    # endpoint. Its full balance vanishes path by path in continuous time.
    def backwards(q, p, time):
        a = q[:, [1, -2]]
        b = p[:, [1, -2]]
        force = (q[:, [1, -2]]*3-q[:, [0, -3]]-q[:, [2, -1]]+eps*a**3)
        f_rev = -(a*b)@sgn
        assoc = (b*b-a*force)@sgn-z*f_rev
        return np.exp(-z*(t-time))*assoc

    back = [np.zeros(len(q0)) for _ in states]
    h = t/(2*steps)
    for k in range(steps):
        g1, g2 = rng.normal(size=(2, len(q0), 2))
        combined = (np.exp(-h)*g1+g2)/np.sqrt(1+np.exp(-2*h))
        for (q, p, integ), path, inv in zip(states, [[combined], [g1, g2]], back, strict=True):
            dt = 2*h/len(path)
            for l, noise in enumerate(path):
                time = 2*k*h+l*dt
                integ += dt/2*np.exp(-z*time)*source(p)
                inv += dt/2*backwards(q, p, time)
                step(q, p, dt, noise)
                inv += dt/2*backwards(q, p, time+dt)
                integ += dt/2*np.exp(-z*(time+dt))*source(p)
    rows, residuals = [], []
    for (q, p, integ), inv in zip(states, back, strict=True):
        bulk = integ*(Hf-z*f)
        cut = integ*etaD
        # Keep the initial control variate; its mean vanishes analytically.
        end = (np.exp(-z*t)*source(p)-source(p0))*f
        residuals.append(bulk+cut-end)
        f_end = -(q[:, [1, -2]]*p[:, [1, -2]])@sgn
        rev = source(p)*(inv-np.exp(-z*t)*f+f_end)
        rows.append(dict(reverse=stats(rev), reverse_rms=rms(rev),
                         bulk=stats(bulk), cut=stats(cut), end=stats(end),
                         balance=stats(residuals[-1]), omit_cut=stats(bulk-end)))
    return dict(time=t, z=z, steps=[steps, 2*steps], estimates=rows,
                paired_balance_change=stats(residuals[1]-residuals[0]))


def trajectory(q0, p0, K, eps, ev, steps, t=2.):
    # Mean force only. Differentiate the integrator in the initial flow
    # direction. W=p_l^2-p_r^2 is a diagnostic, not the asymptotic trial.
    q, p = q0[:, 1:-1].copy(), p0[:, 1:-1].copy()
    K = K[1:-1, 1:-1]
    sgn = np.array([1., -1.])
    def kick(q, dq):
        avg, cov = ev(q[:, [0, -1]])
        a = -(q@K+eps*q**3)
        da = -(dq@K+3*eps*q*q*dq)
        a[:, [0, -1]] += avg
        da[:, [0, -1]] += cov*dq[:, [0, -1]]
        return a, da

    dq = p.copy()
    dp, _ = kick(q, dq)
    val = lambda: p[:, [0, -1]]**2@sgn
    diff = lambda: 2*(p*dp)[:, [0, -1]]@sgn
    initial = val()
    dt = t/steps
    # Triangular primitive for the uniform average on [0,t].
    avg = np.zeros(len(q))
    deriv = np.zeros(len(q))
    a, da = kick(q, dq)
    for j in range(steps+1):
        weight = dt*(.5 if j in (0, steps) else 1.)
        avg += weight/t*val()
        deriv += weight*(1-j/steps)*diff()
        if j == steps:
            break
        p += dt/2*a
        dp += dt/2*da
        q += dt*p
        dq += dt*dp
        a, da = kick(q, dq)
        p += dt/2*a
        dp += dt/2*da
    return avg, rms(avg-initial-deriv)


def case(n, seed):
    count = 32768
    rng = np.random.default_rng(seed)
    K = stiffness(n, 1)
    eps = 1/np.sqrt(n)
    q, p, acc, tries = draw(rng, count, np.linalg.cholesky(np.linalg.inv(K)), eps)
    q, p = q[::2], p[::2]
    ev = conditional(eps, 96)
    a = q[:, [1, -2]]
    mean, cov = ev(a)
    other = conditional(eps, 128)(a)
    quadrature = max(float(np.max(abs(x-y))) for x, y in zip([mean, cov], other))
    step = 1.e-5
    finite_diff = (ev(a+step)[0]-ev(a-step)[0])/(2*step)
    err = float(np.max(abs(finite_diff-cov)))
    assert max(quadrature, err) < 2.e-7
    nl = thermal(q, p, K, eps, ev, rng, 48)
    runs = [trajectory(q[:512], p[:512], K, eps, ev, k) for k in (32, 64, 128)]
    assert runs[2][1] < .35*runs[1][1] < .35**2*runs[0][1]
    alt = trajectory(q[:512], p[:512], K, eps, conditional(eps, 128), 128)
    return dict(n=n, M=1, eps=eps, seed=seed, count=count, accepted=acc, tries=tries,
                quadrature=quadrature, curvature_fd=err, mean_square_force_shift=stats(
                    (mean**2).mean(axis=1)), mean_curvature_shift=stats(cov.mean(axis=1)),
                thermal=nl, auxiliary=dict(time=2., samples=512, steps=[32, 64, 128],
                    identity_rms=[r[1] for r in runs],
                    paired_average_change=rms(runs[1][0]-runs[2][0]),
                    quadrature_change=rms(alt[0]-runs[2][0])))


def independent_repeat():
    # Follow up the 2.30 standard error fluctuation at n=3 in the first draw.
    rng = np.random.default_rng(77003)
    K = stiffness(3, 1)
    eps = 1/np.sqrt(3)
    chol = np.linalg.cholesky(np.linalg.inv(K))
    ev = conditional(eps, 96)
    batches = []
    for _ in range(8):
        q, p, acc, tries = draw(rng, 16384, chol, eps)
        batches.append(dict(accepted=acc, tries=tries,
                            run=thermal(q[::2], p[::2], K, eps, ev, rng, 48)))
    summary = {}
    for key in ['cut', 'balance', 'omit_cut']:
        vals = np.asarray([b['run']['estimates'][1][key] for b in batches])
        size = 16384
        mean = vals[:, 0].mean()
        total = size*len(vals)
        ss = ((size-1)*size*vals[:, 1]**2+size*(vals[:, 0]-mean)**2).sum()
        summary[key] = [float(mean), float(np.sqrt(ss/((total-1)*total)))]
    return dict(n=3, M=1, eps=eps, seed=77003, batch_size=16384,
                fine_summary=summary, batches=batches)


if __name__ == '__main__':
    print(json.dumps(dict(first=[case(3, 77001), case(5, 77002)],
                          repeat=independent_repeat()), indent=2, allow_nan=False))
