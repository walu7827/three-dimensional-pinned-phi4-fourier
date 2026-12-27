"""Stationary conductance of the harmonic crystal (eps = 0) with the Langevin faces.

At eps = 0 the transverse Fourier modes decouple. The mode with S = cos k_2 + cos k_3 is
a chain of n + 1 sites with diagonal 7 - 2S inside, 6 - 2S at the two free ends, couplings
-1, and friction 1 at both ends. Its stationary heat current per unit temperature
difference is the classical transmission integral (Casher--Lebowitz; see Dhar's review)
    g_n(S) = (1/2pi) int_0^infty T_n(omega) d omega,
    T_n = 4 omega^2 |(Phi - omega^2 - i omega Gamma)^{-1}_{0n}|^2 = 4 omega^2 / |det|^2,
and the conductance per unit area of the crystal with M x M transverse sites is the mean
of g_n(S) over k_2, k_3 in (2 pi / M) Z. The script checks this reduction against the
stationary covariance of the full three-dimensional lattice (a Lyapunov equation) for
small n and M, then compares with C_f = (1/2) int w dk of Section 5, which is the
phase average of T_n (the incoherent transmission (1 - R)/(1 + R)).
"""
import numpy as np

from kinetic import collisionless_conductance, reflectivity
from style import DEEP, SEA, RUST, GREY, WIDTH, plt, save

X, WT = np.polynomial.legendre.leggauss(20)


def nodes(a, b, panels):
    """Composite Gauss--Legendre rule, refined geometrically towards both ends."""
    h = (b - a) / panels
    fine = [h * 0.5**j for j in range(1, 45) if h * 0.5**j > 1e-13]
    e = np.unique(np.concatenate([np.linspace(a, b, panels + 1),
                                  [a + x for x in fine], [b - x for x in fine]]))
    mid, rad = (e[:-1, None] + e[1:, None]) / 2, (e[1:, None] - e[:-1, None]) / 2
    return (mid + rad * X).ravel(), (rad * WT).ravel()


def transmission(n, S, w2):
    """T_n = 4 omega^2 / |det(Phi - omega^2 - i omega Gamma)|^2 for sites 0..n."""
    w = np.sqrt(np.maximum(w2, 0))
    inner = 7 - 2 * S - w2 + 0j
    end = 6 - 2 * S - w2 - 1j * w
    p0, p1 = np.ones_like(end), end.copy()
    for j in range(1, n + 1):
        p0, p1 = p1, (end if j == n else inner) * p1 - p0
    with np.errstate(over="ignore"):
        return 4 * w2 / np.abs(p1)**2


def mode_conductance(n, S, panels):
    """g_n(S): the band in theta (omega^2 = 7 - 2S - 2cos theta) plus both evanescent ranges."""
    S = np.asarray(S, float)[:, None]
    th, wt = nodes(0, np.pi, panels)
    w2 = 7 - 2 * S - 2 * np.cos(th)
    band = (transmission(n, S, w2) * np.sin(th) / np.sqrt(w2) * wt).sum(1)
    u, wu = nodes(0, 1, max(panels // 4, 8))
    kmax = np.arccosh((7 - 2 * S) / 2)          # below the band, down to omega = 0
    k = kmax * u
    w2 = 7 - 2 * S - 2 * np.cosh(k)
    w = np.sqrt(np.maximum(w2, 0))
    low = (transmission(n, S, w2) * np.sinh(k) / np.where(w > 0, w, 1) * kmax * wu).sum(1)
    top = 40 / (n + 1)                           # above the band; T < e^{-60} beyond
    k = top * u + 0 * S
    w2 = 7 - 2 * S + 2 * np.cosh(k)
    high = (transmission(n, S, w2) * np.sinh(k) / np.sqrt(w2) * top * wu).sum(1)
    return (band + low + high) / (2 * np.pi)


def crystal_conductance(n, M, panels):
    c = np.cos(2 * np.pi * np.arange(M) / M)
    S = (c[:, None] + c[None, :]).ravel()
    Su, inv = np.unique(np.round(S, 12), return_inverse=True)
    return mode_conductance(n, Su, panels)[inv].mean()


def lattice_conductance(n, M):
    """Stationary current per unit area and unit d from the full lattice covariance."""
    N = (n + 1) * M * M
    idx = np.arange(N).reshape(n + 1, M, M)
    Phi = np.eye(N)                                  # pinning
    for axis, size in ((0, n + 1), (1, M), (2, M)):
        for i in np.ndindex(n + 1, M, M):
            j = list(i)
            j[axis] += 1
            if axis == 0 and j[0] > n:
                continue                             # free normal ends
            j[axis] %= size
            a, b = idx[i], idx[tuple(j)]
            Phi[a, a] += 1
            Phi[b, b] += 1
            Phi[a, b] -= 1
            Phi[b, a] -= 1
    left, right = idx[0].ravel(), idx[n].ravel()
    gam = np.zeros(N)
    gam[left] = gam[right] = 1
    temp = np.zeros(N)
    temp[left], temp[right] = 1.5, 0.5               # d = 1; the response is linear
    A = np.block([[np.zeros((N, N)), np.eye(N)], [-Phi, -np.diag(gam)]])
    Q = np.zeros((2 * N, 2 * N))
    Q[N:, N:] = np.diag(2 * gam * temp)
    I = np.eye(2 * N)
    C = np.linalg.solve(np.kron(A, I) + np.kron(I, A), -Q.ravel()).reshape(2 * N, 2 * N)
    p2 = np.diag(C)[N:]
    return np.mean(temp[left] - p2[left])


def figure(cf):
    fig, ax = plt.subplots(1, 2, figsize=(WIDTH, 2.25),
                           gridspec_kw=dict(width_ratios=[1.25, 1]))
    n, S = 16, 0.0
    th = np.linspace(1e-4, np.pi - 1e-4, 4001)
    T = transmission(n, S, 7 - 2 * S - 2 * np.cos(th))
    R = reflectivity(th, S)
    ax[0].plot(th, T, color=GREY, lw=0.8, label=rf"lattice, $n={n}$")
    ax[0].plot(th, (1 - R) / (1 + R), color=DEEP, lw=1.6, label=r"$(1-\mathcal{R})/(1+\mathcal{R})$")
    ax[0].set_xlim(0, np.pi)
    ax[0].set_ylim(0, 1.3)
    ax[0].set_yticks([0, 0.5, 1])
    ax[0].set_xticks([0, np.pi / 2, np.pi], ["$0$", r"$\pi/2$", r"$\pi$"])
    ax[0].set_xlabel(r"$\theta=|k_1|$,  $k_\perp=(\pi/2,\pi/2)$")
    ax[0].set_ylabel("transmission")
    ax[0].legend(loc="upper center", ncol=2, borderaxespad=0.0, columnspacing=1.5)

    ns = np.arange(3, 21)
    G = np.array([crystal_conductance(m, m, 16 * m) for m in ns])
    err = np.abs(G - np.array([crystal_conductance(m, m, 8 * m) for m in ns]))
    diff = G - cf
    keep = np.abs(diff) > 100 * np.maximum(err, 1e-15)
    assert (diff[keep] > 0).all()
    ax[1].semilogy(ns[keep], diff[keep], "o", color=SEA, ms=4.5)
    ax[1].set_xlabel(r"thickness $n$  (transverse size $M=n$)")
    ax[1].set_ylabel(r"$G^{\mathrm{h}}_n-C_f$")
    ax[1].set_xticks([4, 8, 12, 16])
    for a, t in zip(ax, "ab"):
        a.set_title(f"({t})", loc="left", fontsize=9)
    fig.tight_layout(w_pad=2.0)
    return save(fig, "harmonic"), ns, G, err, keep


if __name__ == "__main__":
    for n, M in ((1, 3), (2, 3), (3, 3), (2, 4)):
        exact, reduced = lattice_conductance(n, M), crystal_conductance(n, M, 64)
        assert abs(exact - reduced) < 1e-12, (n, M, exact, reduced)
        print(f"full lattice n={n} M={M}: {exact:.12f}  mode reduction: {reduced:.12f}")
    cf = collisionless_conductance(64)[0]
    path, ns, G, err, keep = figure(cf)
    print(f"C_f = {cf:.12f}")
    for m, g, e, k in zip(ns, G, err, keep):
        print(f"n=M={m:2d}  G_harm={g:.14f}  G_harm-C_f={g - cf:+.3e}"
              f"  quadrature change={e:.1e}{'' if k else '  (not plotted)'}")
    print("wrote", path)
