"""Deterministic checks of (229) and (232), only for the Hartree slab."""
import json
from collections import Counter

import numpy as np


def rays(T, cells):
    """Average the actual outgoing trace of free transport over [0,T*ell]."""
    a = (np.arange(cells) + .5) * np.pi / cells
    w = np.sqrt(7 - 2 * (np.cos(a)[:, None, None] +
                         np.cos(a)[None, :, None] + np.cos(a)[None, None, :]))
    s = np.sin(a)[:, None, None]
    v = s / w
    c = (1 - np.cos(a)[:, None, None]) ** 2
    R = (c + (w - s)**2) / (c + (w + s)**2)
    trace = np.zeros_like(v)
    for m in range(1, int(T) + 1):
        trace += (-1)**m * R**(m-1) * np.maximum(0., 1 - m/(v*T))
    # Uniform k1 on (0,pi) accounts for half the normalized torus.
    return float(np.mean(v * (1-R) * (1-(1-R)*trace)) / 4)


def slab(n, M, ell, times):
    N = n+1
    eps = np.sqrt(ell/n)
    eye = np.eye(N)
    diff = eye[1:] - eye[:-1]
    plus = eye[1:] + eye[:-1]
    spring = diff.T @ diff
    freq = Counter(tuple(sorted((min(i, M-i), min(j, M-j))))
                   for i in range(M) for j in range(M))
    modes = [(5-2*np.cos(2*np.pi*i/M)-2*np.cos(2*np.pi*j/M), m/M**2)
             for (i, j), m in sorted(freq.items())]
    c = np.zeros(N)
    for _ in range(100):
        update = sum(weight*np.diag(np.linalg.inv(
            spring + np.diag(base+3*eps*c))) for base, weight in modes)
        if np.max(abs(c-update)) < 1e-14:
            break
        c = update
    else:
        raise RuntimeError("Hartree iteration did not converge")
    faces = np.zeros(N)
    faces[0], faces[-1] = 1, -1
    bath = np.diag(np.r_[np.zeros(N), faces])
    w = .5 - np.arange(N)/n
    heat = np.zeros((len(times), 3))
    for base, weight in modes:
        mass = base + 3*eps*c
        drift = np.block([[np.zeros_like(eye), eye],
                          [-(spring+np.diag(mass)), -np.diag(abs(faces))]])
        energy = np.diag(np.r_[w*mass, w])
        energy[:N, :N] += diff.T @ (((w[1:]+w[:-1])/2)[:, None]*diff)
        current = np.zeros_like(energy)
        current[N:, :N] = -plus.T @ diff/2
        current += current.T
        eig, vec = np.linalg.eig(drift)
        inv = np.linalg.inv(vec)
        source = inv @ bath @ inv.T
        pair = eig[:, None] + eig[None, :]
        assert eig.real.max() < 0
        for k, T in enumerate(times):
            t = n*T
            # Exact covariance derivative at t and its record average.
            z = t*pair
            a = np.expm1(z)/z
            avg = (a-1)/z
            small = abs(z) < 1e-4
            x = z[small]
            avg[small] = .5+x/6+x*x/24+x**3/120+x**4/720
            final = vec @ (source*(t*a)) @ vec.T
            mean = vec @ (source*(t*avg)) @ vec.T
            assert max(abs(final.imag).max(), abs(mean.imag).max()) < 1e-9
            heat[k] += weight*np.array([
                .5 - np.sum(bath*mean.real)/2,
                np.sum(energy*final.real)/(2*t),
                np.sum(current*mean.real)/(2*n)])
    out = []
    for T, (direct, stored, current) in zip(times, heat):
        err = abs(direct-stored-current)
        assert err < 1e-10
        out.append(dict(n=n, M=M, ell=ell, epsilon=eps, t_over_n=T,
                        bath=direct, storage=stored, bulk=current, error=err))
    return out


if __name__ == "__main__":
    times = [1., 4.]
    result = dict(rays=[dict(t_over_n=t, cells=m, value=rays(t, m))
                        for t in times for m in (64, 128)],
                  slabs=[row for n in (8, 16, 32)
                         for row in slab(n, n, .25, times)])
    print(json.dumps(result, indent=2))
