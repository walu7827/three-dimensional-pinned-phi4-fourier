"""Deterministic Fourier checks for ROUND82. No microscopic limit is inferred."""
import json
import numpy as np


def flat():
    # g=mu=1. This point has zero gradient and zero entire Hessian.
    c = 2 / (7 + np.sqrt(45))
    k = np.array([2*np.arccos(c), np.pi, np.pi])
    p = np.array([0., np.pi/2, -np.pi/2])
    u = 2*np.sqrt(7-2*c)
    s = np.sin(k/2)
    d = s@s + u*u
    a, tau = s/np.sqrt(d), u*u/d
    b = tau*np.cos(k/2)/2

    def data(t):
        h, v = a@np.sin(t), a*np.cos(t)
        pol = h*h + b@np.cos(t) + tau*(u*u-28)/16
        grad = 2*h*v-b*np.sin(t)
        hess = 2*np.outer(v, v)-np.diag(2*h*a*np.sin(t)+b*np.cos(t))
        return pol, grad, hess

    def entries(t):
        return data(t)[2][[0, 0, 1], [1, 2, 1]]

    defect = max(np.max(np.abs(x)) for x in data(p))
    assert defect < 1e-14
    rows = []
    for step in (0.02, 0.01, 0.005):
        jac = np.stack([(entries(p+v)-entries(p-v))/(2*step)
                        for v in step*np.eye(3)], axis=1)
        sv = np.linalg.svd(jac, compute_uv=False)
        assert min(sv) > .04
        rows.append(dict(step=step, singular=sv.tolist()))
    return k, u, dict(k=k.tolist(), p=p.tolist(), u=u, defect=float(defect),
                      hessian_entry_jacobian=rows)


def count(n, k, u, sign, shift):
    # Uniform quadrature, using independent relative momentum on the torus.
    t = 2*np.pi*(np.arange(n)+shift)/n
    plus = [np.cos(v/2+t) for v in k]
    minus = [np.cos(v/2-t) for v in k]
    widths = 2.**(-np.arange(4, 9))
    hits = np.zeros(len(widths), dtype=np.int64)
    for i in range(n):
        a = np.sqrt(7-2*(plus[0][i]+plus[1][:, None]+plus[2]))
        b = np.sqrt(7-2*(minus[0][i]+minus[1][:, None]+minus[2]))
        err = np.abs(a+sign*b-u)
        hits += [np.count_nonzero(err <= r) for r in widths]
    frac = hits/n**3
    if sign == -1:
        assert np.all(frac == 1)
    return dict(n=n, offset=shift, widths=widths.tolist(), fraction=frac.tolist(),
                scaled=(frac*np.sqrt(abs(u)/widths)).tolist() if u else None)


def face(n):
    # At transverse zero, first layer squared mass at the lower edge.
    t = np.pi*np.arange(1, n)/n
    r = 1/n
    band = np.sqrt(3-2*np.cos(t)) <= 1+r
    mass = float(2*np.sum(np.sin(t[band])**2)/n)
    raw = float(band.sum()/n)
    assert mass < 2*r and raw > r
    return dict(n=n, width=r, fraction=raw, first_layer_mass=mass,
                fraction_over_sqrt_r=raw/np.sqrt(r), mass_over_r32=mass/r**1.5)


if __name__ == '__main__':
    k, u, info = flat()
    grid = [(96, 0.), (160, .37), (256, .11)]
    cases = dict(flat=(k, u, 1), edge=(np.full(3, np.pi), 2*np.sqrt(7), 1),
                 atom=(np.zeros(3), 0., -1))
    result = dict(model='mu=g=1, auxiliary Fourier quadrature', flat=info,
                  pair={name: [count(n, *args, shift) for n, shift in grid]
                        for name, args in cases.items()},
                  face=[face(2**j) for j in (10, 12, 14, 16, 18)])
    print(json.dumps(result, indent=2, allow_nan=False))
