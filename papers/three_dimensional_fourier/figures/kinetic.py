"""Dispersion, normal velocity and face reflectivity of Section 5; the constant C_f.

All quantities are the closed formulas of the paper:
    Omega(k)^2 = 7 - 2 sum_r cos k_r,   v = d Omega / d k_1,
    R = (a^2 + (Omega - sin t)^2) / (a^2 + (Omega + sin t)^2),  t = |k_1|, a = 1 - cos t,
    w = |v| (1 - R) / (1 + R),   C_f = (1/2) int w dk   (normalized Haar measure on T^3).
The integrand of C_f is a real-analytic periodic function, so the midpoint rule on an
N^3 grid converges faster than any power of 1/N; the script prints successive values.
"""
import numpy as np

from style import DEEP, SEA, RUST, GREY, WIDTH, plt, save

# Transverse momenta (k_2, k_3) shown in the figure, labelled by S = cos k_2 + cos k_3.
MODES = [((0.0, 0.0), DEEP, "-"), ((np.pi / 2, np.pi / 2), SEA, "--"),
         ((np.pi, np.pi), RUST, "-.")]


def omega(k1, S):
    return np.sqrt(7 - 2 * np.cos(k1) - 2 * S)


def reflectivity(theta, S):
    Om, a, s = omega(theta, S), 1 - np.cos(theta), np.abs(np.sin(theta))
    return (a**2 + (Om - s)**2) / (a**2 + (Om + s)**2)


def face_weight(k1, S):
    """w from eq. (wall), in the form |v| (1 - R)/(1 + R)."""
    v = np.sin(k1) / omega(k1, S)
    R = reflectivity(np.abs(k1), S)
    return np.abs(v) * (1 - R) / (1 + R)


def collisionless_conductance(N):
    k = -np.pi + 2 * np.pi * (np.arange(N) + 0.5) / N
    k1, k2, k3 = np.meshgrid(k, k, k, indexing="ij")
    S = np.cos(k2) + np.cos(k3)
    w = face_weight(k1, S)
    Om2 = omega(k1, S)**2
    v2 = np.sin(k1)**2 / Om2
    # Closed form w = 2 Omega^2 v^2 / (Omega^2 + 2a), using a^2 + sin^2 = 2a.
    assert np.allclose(w, 2 * Om2 * v2 / (Om2 + 2 * (1 - np.cos(k1))), rtol=1e-12)
    ratio = (w / v2)[v2 > 1e-12]
    return 0.5 * w.mean(), ratio.min(), ratio.max()


def figure():
    k = np.linspace(-np.pi, np.pi, 801)
    theta = np.linspace(0, np.pi, 801)
    fig, ax = plt.subplots(1, 3, figsize=(WIDTH, 1.95))
    for (k2, k3), color, ls in MODES:
        S = np.cos(k2) + np.cos(k3)
        lab = {2.0: r"$k_\perp=(0,0)$", 0.0: r"$k_\perp=(\pi/2,\pi/2)$",
               -2.0: r"$k_\perp=(\pi,\pi)$"}[round(S, 6) + 0.0]
        ax[0].plot(k, omega(k, S), color=color, ls=ls, label=lab)
        ax[1].plot(k, np.sin(k) / omega(k, S), color=color, ls=ls)
        ax[2].plot(theta, reflectivity(theta, S), color=color, ls=ls)
    ticks = ([-np.pi, 0, np.pi], [r"$-\pi$", "$0$", r"$\pi$"])
    for a in ax[:2]:
        a.set_xticks(*ticks)
        a.set_xlabel(r"$k_1$")
        a.set_xlim(-np.pi, np.pi)
    ax[0].set_ylabel(r"$\Omega(k)$")
    ax[0].set_ylim(0, 3.9)
    ax[1].set_ylabel(r"$v=\partial_{k_1}\Omega$")
    ax[1].axhline(0, color=GREY, lw=0.5)
    ax[2].set_xticks([0, np.pi / 2, np.pi], ["$0$", r"$\pi/2$", r"$\pi$"])
    ax[2].set_xlim(0, np.pi)
    ax[2].set_ylim(0, 1.02)
    ax[2].set_xlabel(r"$\theta=|k_1|$")
    ax[2].set_ylabel(r"reflectivity $\mathcal{R}$")
    for a, t in zip(ax, "abc"):
        a.set_title(f"({t})", loc="left", fontsize=9)
    fig.tight_layout(w_pad=1.2)
    handles, labels = ax[0].get_legend_handles_labels()
    fig.legend(handles, labels, loc="lower center", ncol=3, handlelength=2.6,
               bbox_to_anchor=(0.5, 0.98), columnspacing=2.5)
    return save(fig, "kinetic")


if __name__ == "__main__":
    for N in (16, 32, 64, 128):
        cf, lo, hi = collisionless_conductance(N)
        print(f"N={N:4d}  C_f={cf:.15f}  min w/v^2={lo:.6f}  max w/v^2={hi:.6f}")
    print("wrote", figure())
