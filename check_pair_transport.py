"""Finite algebra checks for (2211), (2215) and (2218). No DC simulation."""
import json
import numpy as np


def omega(k, shift=0.):
    return np.sqrt(7 + shift - 2 * np.cos(k).sum(axis=-1))


def grid(N):
    return np.indices((N,) * 3).reshape(3, -1).T


def pair(N, label):
    k = grid(N) * (2 * np.pi / N)
    p = np.asarray(label) * (2 * np.pi / N)
    g = .5 / omega(k) + .5 / omega(p-k)
    frame = np.linalg.qr(np.column_stack((np.ones(len(k)), g)))[0]
    shift = .3 / np.sqrt(N-1)  # a prescribed test mass
    diff = omega(k, shift) - omega(p-k, shift)
    return frame, diff


def compression(N):
    # Full relative grid of two pairs. Compare to the single-pair diagonal sum.
    p, r = np.array([1, 1, 0]), np.array([0, -1, 0])
    a, da = pair(N, p)
    b, db = pair(N, r)
    q = np.linalg.norm([p, r]) * (2*np.pi/N)
    U = np.kron(a, b)
    w = (da[:, None] + db).reshape(-1)/q
    W = w[:, None]*U
    D = W.T @ W
    split = (np.kron((a*da[:, None]).T @ (a*da[:, None]), np.eye(2))
             + np.kron(np.eye(2), (b*db[:, None]).T @ (b*db[:, None])))/q**2
    c = np.array([1., -2., 3., 1.])/np.sqrt(15.)
    y = -1j*(W @ np.linalg.solve(D, c))/((N-1)*q)
    z = 1j*(N-1)*q*w*y - U @ c
    # Swap negative legs and keep both pair totals. This requires l=k+r-p.
    idx = np.ravel_multi_index(((grid(N)+r-p) % N).T, (N,)*3)
    sl = np.arange(N**3)*N**3 + idx
    moved = np.linalg.norm(U[sl].T @ z[sl])
    err = max(np.linalg.norm(D-split), np.linalg.norm(U.T @ z))
    assert err < 2e-12 and np.linalg.eigvalsh(D)[0] > 0
    return dict(N=N, smallest=float(np.linalg.eigvalsh(D)[0]),
                swapped_projection=float(moved), compression_error=float(err))


def layers(N):
    # One active pair with coherent total momenta. An independent spectator
    # at zero total momentum and unit norm would leave these norms unchanged.
    n = N-1
    labels = [a for a in range(-N//4, N//4+1) if a]
    data = np.zeros((N, N**3), complex)
    square = 0.
    k = grid(N)
    for a in labels:
        U, d = pair(N, [a, 0, 0])
        q = abs(a)*2*np.pi/N
        W = U*(d/q)[:, None]
        c = np.array([1., 1.])*np.sign(a)/np.sqrt(2*len(labels))
        raw = -1j*W @ np.linalg.solve(W.T @ W, c)
        square += np.vdot(raw, raw).real
        partner = np.ravel_multi_index((([a, 0, 0]-k) % N).T, (N,)*3)
        data[k[:, 0], partner] = raw/(n*q)
    traces = np.linalg.norm(np.fft.ifft(data, axis=0, norm='ortho'), axis=1)
    bound = np.sqrt(square * sum((N/(2*np.pi*n*a))**2 for a in labels))
    ratio = np.sqrt(N)*max(traces)/bound
    assert 0 < ratio <= 1+1e-12
    return dict(N=N, modes=len(labels), scaled_left=float(np.sqrt(N)*traces[0]),
                scaled_right=float(np.sqrt(N)*traces[-1]), ratio=float(ratio))


def recurrence():
    # One transverse block with distinct layer masses, five spectator modes.
    rng = np.random.default_rng(8901)
    N = 11
    shape = (N, 5)
    sample = lambda: rng.normal(size=shape)+1j*rng.normal(size=shape)
    p, m = sample(), sample()
    h = 1j*np.linspace(-2, 2, shape[1])
    diag = 7-2*np.cos(2*np.pi/N)-2*np.cos(4*np.pi/N)+.1*rng.random(N)
    diag[[0, -1]] -= 1
    K = np.diag(diag)-np.eye(N, k=1)-np.eye(N, k=-1)
    f, g = -K @ p+h*m, m+h*p
    errors = []
    for face, step in [(0, 1), (N-1, -1)]:
        prev, now = 0., p[face]
        err = 0.
        for depth in range(5):
            l = face+step*depth
            pos = g[l]-h*now
            err = max(err, np.linalg.norm(now-p[l]), np.linalg.norm(pos-m[l]))
            prev, now = now, f[l]+diag[l]*now-prev-h*pos
        errors.append(float(err))
    assert max(errors) < 1e-10
    return errors


if __name__ == '__main__':
    print(json.dumps(dict(compression=[compression(n) for n in (4, 6, 8, 10)],
                          layers=[layers(n) for n in (8, 16, 24, 32)],
                          recurrence=recurrence()), indent=2))
