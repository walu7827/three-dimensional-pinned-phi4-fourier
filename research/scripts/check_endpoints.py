"""Independent finite harmonic checks, all transverse modes for M=3."""
import json
import numpy as np


def sector(n, mass, k):
    N = n + 1
    m = 2*N
    diff = np.diff(np.eye(N), axis=0)
    K = mass*np.eye(N) + diff.T @ diff
    e, V = np.linalg.eigh(K)
    root = (V*np.sqrt(e)) @ V.T
    q = np.c_[np.linalg.inv(root), np.zeros((N, N))]
    p = np.eye(m)[N:]
    bath = np.diag([1.] + [0.]*(N-2) + [1.])
    A = np.block([[np.zeros_like(K), root], [-root, -bath]])
    # Orthonormal centered quadratic functions (x'Hx-tr H)/sqrt(2).
    i, j = np.triu_indices(m)
    h = np.zeros((len(i), m, m))
    h[np.arange(len(i)), i, j] = np.where(i == j, 1., 1/np.sqrt(2))
    h = h + np.triu(h, 1).transpose(0, 2, 1)
    flat = h.reshape(len(h), -1)
    def quad(mat):
        return np.sqrt(2)*flat @ mat.ravel()
    L = flat @ (h @ A + A.T @ h).reshape(len(h), -1).T
    th = np.where((i < N) == (j < N), 1., -1.)
    Id = np.eye(len(h))
    lam, U = np.linalg.eig(2*n*L)
    P = ((U*(np.expm1(lam)/lam)) @ np.linalg.inv(U))
    assert np.max(abs(P.imag)) < 1e-8
    P = P.real
    B = th[:, None]*(Id-P)
    assert np.max(abs(B-B.T)) < 1e-9
    s, O = np.linalg.eigh(B)
    sig = quad((np.outer(p[0], p[0])-np.outer(p[-1], p[-1]))/2)
    u = np.linalg.solve(-L, sig)
    G = 0.5-sig@u
    I = np.array([quad(-np.outer(p[r]+p[r+1], q[r+1]-q[r])/2)
                  for r in range(n)])
    W = []
    for r in range(n):
        f = (np.arange(N) <= r).astype(float)-0.5
        bonds = diff @ q
        W.append(quad((p.T @ np.diag(f) @ p+mass*q.T @ np.diag(f) @ q
                    +bonds.T @ np.diag((f[:-1]+f[1:])/2) @ bonds)/2))
    W = np.array(W)
    # Directly integrate the finite-time triangular bath covariance in (1).
    powers = [Id]
    for _ in range(2*k):
        powers.append(P @ powers[-1])
    y = np.linalg.solve(L, np.linalg.solve(L, sig))
    F = [j*n/2-sig @ (powers[j]-Id-j*n*L) @ y for j in range(2*k)]
    H = sum(F[j+k]-F[j] for j in range(k))/(n*k*k)
    block = np.linalg.solve(L, powers[k]-Id)
    a = th*(block @ sig)/(k*np.sqrt(n))
    d = -th[:, None]*(block @ I.T)/(k*np.sqrt(n))
    storage = th[:, None]*((Id-powers[k]) @ W.T)/(k*np.sqrt(n))
    Dk = -th*(sum(powers[:k]) @ I.mean(axis=0))*np.sqrt(n)/k
    c = O.T @ a
    plus = (c[s>0]**2/s[s>0]).sum()
    minus = -(c[s<0]**2/s[s<0]).sum()
    disp = ((O.T @ (d-d.mean(axis=1, keepdims=True)))/s[:, None])
    ebar = sum(powers[:k]) @ W.T/(k*np.sqrt(n))
    assert np.sum(disp**2) <= np.sum(ebar**2)+1e-8
    errs = [abs(H-G-plus+minus), np.max(abs(d+storage-a[:, None])),
            np.max(abs(I @ (th*u)-G))]
    for v in (a, Dk):
        z = O.T @ v
        for degree in (8, 128, 2048):
            rem = abs(np.sum(z*z*(1-s*s/4)**degree/s))
            assert rem <= 2*np.sum((z/s)**2)/np.sqrt(degree)+1e-12
    assert max(errs) < 1e-8
    return np.array([G, H, plus, minus, *errs])


def run():
    rows = []
    for n in (2, 4, 6):
        for k in (1, 4, 16):
            # Orthonormal real transverse modes, count multiplicity then divide by D.
            vals = np.array([sector(n, mass, k) for mass in (1, 4, 7)])
            avg = np.array([1, 4, 4]) @ vals[:, :4]/9
            rows.append(dict(n=n, k=k, G=avg[0], H=avg[1],
                             positive=avg[2], negative=avg[3],
                             max_errors_317_322_section=vals[:, 4:].max(axis=0).tolist()))
    print(json.dumps(dict(model="harmonic eps=0, M=3, nu=g=1", rows=rows), indent=2))


if __name__ == "__main__":
    run()
