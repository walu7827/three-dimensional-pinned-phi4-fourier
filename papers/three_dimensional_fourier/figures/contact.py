"""Excess resistance in the synthetic finite-dimensional examples of Appendix L.

This uses the construction of check_contact.py (one directory up): a finite even space
with two null vectors, a positive odd collision matrix and a synthetic wall. It is not
the lattice, and no coefficient of the crystal is computed. The two curves in panel (a)
are the independent even-field (primal) and odd-flux (Schur formula (schur)) computations
of R(ell) = 1/G - ell/K. Panel (b) shows the two estimators of Xi from Section 6.
"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import check_contact as cc  # noqa: E402
from style import DEEP, SEA, RUST, GREY, WIDTH, plt, save  # noqa: E402


def example(seed, decoupled):
    """The construction in check_contact.run, returning its quantities instead of asserting."""
    rng = np.random.default_rng(seed)
    N = 6
    V = np.diag(np.linspace(.24, .95, N))
    wall = np.diag(np.linspace(.7, 1.2, N)) @ V @ V
    C = np.stack((np.ones(N), np.linspace(.33, 1, N)), axis=1)
    complement = np.linalg.qr(C, mode="complete")[0][:, 2:]
    A = complement @ np.diag(rng.uniform(.5, 2, N - 2)) @ complement.T
    X = rng.normal(size=(N, N))
    B = np.eye(N) + X.T @ X / N
    W = V @ np.linalg.solve(wall, V)
    if decoupled:
        B = W.copy()
    D = V @ np.linalg.solve(B, V)
    P = C.T @ V
    M = P @ np.linalg.solve(B, P.T)
    U = np.linalg.solve(B, P.T) @ np.linalg.inv(M)
    K = M[0, 0]
    a = M[:, 0] / K
    m = np.linalg.inv(M)[1, 1]
    Z = np.linalg.svd(P, full_matrices=True)[2][2:].T
    L = Z.T @ V @ np.linalg.pinv(A, hermitian=True) @ V @ Z

    def contact(h):
        T = cc.end_cost(L, Z.T @ B @ Z, h, True)
        return U.T @ (W - W @ Z @ np.linalg.solve(T + Z.T @ W @ Z, Z.T @ W)) @ U

    def resistance(length):
        H = cc.end_cost(D, A, length / 2, False)
        t = C[:, 0] / 2
        x = np.linalg.solve(wall + H, wall @ t)
        return 1 / (2 * (x @ H @ x + (t - x) @ wall @ (t - x)))

    def predicted(length):
        F = contact(length / 2)
        return 2 * (a @ F @ a) - 4 * (F[1] @ a)**2 / (length * m + 2 * F[1, 1])

    limit = contact(np.inf)
    return dict(K=K, R_inf=2 * (a @ limit @ a), Xi=4 * (limit[1] @ a)**2 / m,
                R_0=2 / wall.sum(), primal=lambda x: resistance(x) - x / K,
                dual=predicted, S=resistance)


def figure(seeds=(2, 7, 31)):
    fig, ax = plt.subplots(1, 2, figsize=(WIDTH, 2.35))
    lengths = np.geomspace(.05, 80, 39)
    fine = np.geomspace(.05, 80, 400)
    report = {}
    for seed, color, mk in zip(seeds, (SEA, DEEP, RUST), ("s", "o", "^")):
        ex = example(seed, False)
        ax[0].plot(fine, [ex["dual"](x) for x in fine], color=color, lw=1.1)
        ax[0].plot(lengths, [ex["primal"](x) for x in lengths], mk, mfc="white",
                   color=color, ms=3.4, mew=0.8)
        ax[0].axhline(ex["R_inf"], color=color, lw=0.6, ls=":")
        report[seed] = ex
        flat = example(seed, True)
        assert max(abs(flat["primal"](x) - flat["R_0"]) for x in lengths) < 1e-9
    R0 = report[seeds[0]]["R_0"]
    ax[0].axhline(R0, color=GREY, lw=0.6, ls="--")
    ax[0].annotate(r"$C_f^{-1}$ analogue", (6, R0), xytext=(0, -9),
                   textcoords="offset points", fontsize=7.5, color=GREY)
    ax[0].plot([], [], color=GREY, lw=1.1, label="odd-flux formula")
    ax[0].plot([], [], "o", mfc="white", color=GREY, ms=3.4, mew=0.8,
               label="even-field minimum")
    ax[0].set_xscale("log")
    ax[0].set_ylim(R0 - 0.02, None)
    ax[0].set_xlabel(r"thickness $\ell$")
    ax[0].set_ylabel(r"$R(\ell)=S(\ell)-\ell/K$")
    ax[0].legend(loc="center right", fontsize=7.5, handlelength=1.8)

    ex = report[7]
    ell = np.geomspace(2, 400, 60)
    gap = np.array([x * (ex["R_inf"] - ex["primal"](x)) for x in ell])
    S = ex["S"]
    three = np.array([4 * x / 3 * (3 * S(2 * x) - 2 * S(x) - S(4 * x)) for x in ell])
    ax[1].plot(ell, gap, color=DEEP, label=r"$\ell\,[R_\infty-R(\ell)]$")
    ax[1].plot(ell, three, color=DEEP, ls="--",
               label=r"$\frac{4\ell}{3}[3S(2\ell)-2S(\ell)-S(4\ell)]$")
    ax[1].axhline(ex["Xi"], color=GREY, lw=0.8, ls=":")
    ax[1].annotate(r"$\Xi=4b^2/m$", (2.1, ex["Xi"]), xytext=(0, -10),
                   textcoords="offset points", fontsize=7.5, color=GREY)
    ax[1].set_xscale("log")
    ax[1].set_xlabel(r"thickness $\ell$")
    ax[1].set_ylabel(r"estimate of $\Xi$")
    ax[1].legend(loc="lower right", fontsize=7.5)
    for a, t in zip(ax, "ab"):
        a.set_title(f"({t})", loc="left", fontsize=9)
    fig.tight_layout(w_pad=2.0)
    return save(fig, "contact"), report


if __name__ == "__main__":
    # The reconstruction must agree with the checked script.
    for seed in (2, 7, 31):
        for case in (True, False):
            ex = example(seed, case)
            worst = max(abs(ex["primal"](x) - ex["dual"](x)) for x in np.geomspace(.05, 80, 39))
            assert worst == cc.run(seed, case), (seed, case)
    path, report = figure()
    for seed, ex in report.items():
        print(f"seed={seed}: K={ex['K']:.6f} R_0={ex['R_0']:.6f} "
              f"R_inf={ex['R_inf']:.6f} Xi={ex['Xi']:.3e}")
    print("wrote", path)
