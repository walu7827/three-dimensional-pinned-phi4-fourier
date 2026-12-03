"""Finite-slab Hartree covariance entering the bound for the crossed diagram.

The unit-temperature, unit-spring, unit-pinning slab has M=n, N=n+1 and
epsilon^2 n=1/8. Only the two normal faces are damped. The result is a
deterministic quadrature of the harmonic comparison process.
"""
import argparse
import json
import numpy as np


def slab_matrices(n):
    layers = n + 1
    vals = 2 * (1 - np.cos(2 * np.pi * np.arange(n) / n))
    # The tolerance only groups symmetry-related roundoff in the mode energies.
    shifts, modes, counts = np.unique(np.round(vals[:, None] + vals, 13),
                                      return_inverse=True, return_counts=True)
    modes = modes.reshape(n, n)
    eps = np.sqrt(0.125 / n)
    normal = np.diag(np.r_[2., np.full(layers - 2, 3.), 2.])
    normal -= np.eye(layers, k=1) + np.eye(layers, k=-1)
    var = np.ones(layers)
    for iteration in range(100):
        eig, basis = np.linalg.eigh(normal + np.diag(3 * eps * var))
        inv = 1 / (shifts[:, None] + eig)
        new = (basis**2) @ ((counts / n**2) @ inv)
        if np.max(np.abs(new - var)) < 2e-14:
            break
        var = new
    else:
        raise RuntimeError("Hartree fixed point did not converge")
    stiffness = normal + np.diag(3 * eps * var) + shifts[:, None, None] * np.eye(layers)
    damp = np.diag(np.r_[1., np.zeros(layers - 2), 1.])
    drift = np.zeros((len(shifts), 2*layers, 2*layers))
    drift[:, :layers, layers:] = np.eye(layers)
    drift[:, layers:, :layers] = -stiffness
    drift[:, layers:, layers:] = -damp
    initial = np.zeros((len(shifts), 2*layers, layers))
    initial[:, :layers] = (basis * inv[:, None, :]) @ basis.T
    return modes, drift, initial


def step_matrix(drift, step):
    # Local Taylor remainder in any subordinate norm is bounded by
    # exp(r) r^33/33!, with r = ||step * drift||_infty after scaling.
    scale = max(0, int(np.ceil(np.log2(max(1, np.linalg.norm(
        drift, ord=np.inf, axis=(1, 2)).max() * step)))))
    small = step * drift / 2**scale
    term = np.broadcast_to(np.eye(drift.shape[-1]), drift.shape).copy()
    total = term.copy()
    for k in range(1, 33):
        term = term @ small / k
        total += term
    for _ in range(scale):
        total = total @ total
    return total


def run(n, dt):
    modes, drift, state = slab_matrices(n)
    step = step_matrix(drift, dt)
    layers = n + 1
    times = np.arange(round(n / dt) + 1) * dt
    if abs(times[-1] - n) > 1e-12:
        raise ValueError("dt must divide the time horizon")
    profile = []
    for index in range(len(times)):
        freq = state[:, :layers][modes]
        real_space = np.fft.ifft2(freq, axes=(0, 1)).real
        profile.append(float(np.sqrt(np.sum(real_space**4) / layers)))
        if index + 1 < len(times):
            state = step @ state
    h = np.array(profile)

    def moments(stride):
        s = slice(None, None, stride)
        b0 = np.trapezoid(h[s], times[s])
        b1 = np.trapezoid((h * times)[s], times[s])
        return [float(b0), float(b1), float(layers*b0*b1/n**2)]

    if (len(times) - 1) % 2:
        raise ValueError("coarse integration grid must end at n")
    fine, coarse = moments(1), moments(2)
    return dict(n=n, M=n, T=n, dt=dt, ell=0.125, b0=fine[0], b1=fine[1],
                normalized_product=fine[2], coarse_product=coarse[2],
                h_at_T=h[-1], samples=profile)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("n", type=int, nargs="+")
    parser.add_argument("--dt", type=float, default=0.125)
    args = parser.parse_args()
    print(json.dumps([run(n, args.dt) for n in args.n], separators=(",", ":")))
