"""Check (29)-(34) against finite damped matrices. NumPy only.

The continuous contour is integrated numerically. This checks conventions
and both positions of the source, not a uniform estimate or the kinetic limit.
"""
import json
import numpy as np
from check_crossed_clock import slab_matrices, step_matrix

N_BONDS = 20
WIDTH = N_BONDS
RADIUS = N_BONDS // 5
PAIRS = [(0, 0), (2, 4), (1, 18), (10, 10), (0, 20), (7, 11)]
ETA = 0.15
TRIPS = 2


def masses():
    n = N_BONDS
    eps = np.sqrt(0.125 / n)
    transverse = 2 - 2 * np.cos(2 * np.pi * np.arange(WIDTH) / WIDTH)
    normal = 2 - 2 * np.cos(2 * np.pi * np.arange(n + 1) / (n + 1))
    bare = 1 + normal[:, None, None] + transverse[:, None] + transverse
    mass = 0.
    for _ in range(100):
        mass = 3 * eps * np.mean(1 / (bare + mass))
    modes, drift, _ = slab_matrices(n)
    free = np.r_[2., np.full(n - 1, 3.), 2.]
    offset = -np.diag(drift[modes[0, 0], n+1:, :n+1]) - free - mass
    return mass, offset[:RADIUS+1], transverse


def green(z, d, layer, rho=None):
    """Return numerator G(1-Q) in (32), and Q, for each frequency."""
    n = N_BONDS
    z = np.asarray(z, dtype=complex)
    if rho is None:
        c = 2 + d + z*z
        root = np.sqrt(c*c - 4)
        rho = 2 / np.where(abs(c+root) > abs(c-root), c+root, c-root)
    b = 1 - z
    # Left regular solution and coefficients evaluated by forward steps.
    u = [np.ones_like(z)]
    prev = b
    A, C = 1 - b*rho, b*rho - rho*rho
    for j in range(n//2):
        v = layer[j] if j < len(layer) else 0.
        A = A + v*u[j]*rho**(j+1)
        C = C - v*u[j]*rho**(1-j)
        u.append((rho + 1/rho + v)*u[j] - prev)
        prev = u[j]
    # Two right-to-left solutions through the left layer.
    waves = []
    for sign in (1, -1):
        f = [rho**(sign*j) for j in range(n//2+2)]
        for j in range(len(layer)-1, 0, -1):
            f[j-1] = (rho + 1/rho + layer[j])*f[j] - f[j+1]
        waves.append(f)
    plus, minus = waves
    Q = (C/A)**2 * rho**(2*n)
    result = []
    for i, j in PAIRS:
        if 2*j >= n:
            val = rho*(1-rho*rho)*rho**n*u[i]*u[n-j]
        else:
            val = rho*u[i]*(A*plus[j] + C*rho**(2*n)*minus[j])
        result.append(val/A**2)
    return np.stack(result, axis=-1), Q[..., None]


def finite(d, layer, t):
    n = N_BONDS
    size = n + 1
    diag = np.full(size, d + 2)
    diag[[0, -1]] -= 1
    diag[:len(layer)] += layer
    diag[-len(layer):] += layer[::-1]
    K = np.diag(diag) - np.eye(size, k=1) - np.eye(size, k=-1)
    damping = np.diag(np.r_[1., np.zeros(n-1), 1.])
    drift = np.block([[np.zeros_like(K), np.eye(size)], [-K, -damping]])
    covariance = step_matrix(drift[None], t)[0, :size, :size] @ np.linalg.inv(K)
    pos = tuple(zip(*PAIRS))
    errors = []
    for z in (0., 0.15+1.6j, -0.15+2.1j, 0.22+3.4j):
        G, Q = green(z, d, layer)
        direct = np.linalg.inv(K + z*damping + z*z*np.eye(size))[pos]
        errors.append(float(np.max(abs(G/(1-Q)-direct))))
    return covariance[pos], max(errors)


def contour(d, layer, t, cutoff, step, angles):
    """Cut jump, left line, constant residue balance and omitted right tail."""
    def paths(z, rho=None):
        main, Q = green(z, d, layer, rho)
        return main * sum(Q**j for j in range(TRIPS))

    theta = (np.arange(angles) + 0.5) * np.pi / angles
    omega = np.sqrt(d + 2 - 2*np.cos(theta))
    z = 1j*omega
    jump = paths(z, np.exp(-1j*theta)) - paths(z, np.exp(1j*theta))
    cut = np.mean((np.exp(z*t) * np.sin(theta) / omega * (-1/z))[:, None]
                  * jump, axis=0).real
    main, Q = green(0., d, layer)
    static = (main * Q**TRIPS / (1-Q)).real
    # Positive imaginary half of each line. Conjugation gives the other half.
    freq = (np.arange(round(cutoff/step)) + 0.5)*step
    lines = []
    for re in (-ETA, ETA):
        z = re + 1j*freq
        if re < 0:
            G = paths(z)
        else:
            main, Q = green(z, d, layer)
            G = main * Q**TRIPS / (1-Q)
        lines.append((step/np.pi) * np.sum((-np.exp(z*t)/z)[:, None]*G, axis=0).real)
    return cut + static + sum(lines), [float(np.max(abs(term))) for term in
                                       (cut, static, *lines)]


def run():
    mass, layer, transverse = masses()
    report = []
    for mode in ((0, 0), (2, 5)):
        d = 1 + mass + sum(transverse[i] for i in mode)
        for t in (2., 15., 36.):
            direct, err = finite(d, layer, t)
            rows = []
            for cutoff, step, angles in ((48., .0125, 512), (96., .00625, 1024)):
                value, terms = contour(d, layer, t, cutoff, step, angles)
                rows.append(dict(cutoff=cutoff, step=step, angles=angles,
                                 term_maxima=terms, max_abs_error=float(np.max(abs(value-direct)))))
            report.append(dict(mode=mode, time=t, resolvent_error=err, quadratures=rows))
            assert err < 1e-10
            assert rows[-1]['max_abs_error'] < 1e-6
    return dict(n=N_BONDS, M=WIDTH, ell=0.125, pairs=PAIRS, radius=RADIUS,
                eta=ETA, trips=TRIPS, mass=mass, layer=layer.tolist(), checks=report)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
