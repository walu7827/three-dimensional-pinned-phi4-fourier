"""Finite Gibbs algebra for (887)-(894). The reference has its own cutoff.
Run with OPENBLAS_NUM_THREADS=1. No large-size extrapolation.
"""
import json
import numpy as np
from check_return_flux import slab_matrices
from grade_hermite import assemble

norm = np.linalg.norm
solve = np.linalg.solve


def test(layers, top, order):
    T, b, theta, _, j = slab_matrices(layers, top, order, assemble=assemble)
    K = (layers-1)*T
    B = np.sqrt(layers-1)*b
    u = solve(K, B)
    v = solve(K, theta*u)
    G = .5-B@u
    k = int(sum(j == 2))
    # (716) at d=4 has empty correction space.
    p = np.zeros_like(B)
    p[:k] = solve(K[:k, :k], B[:k])
    w = K@p-B
    g = .5-B@p
    checks = [norm(w[j != 4]), norm(K.T-theta[:, None]*K*theta, np.inf)]
    trials = []
    for d in range(2, top-3, 2):
        h, m = int(sum(j <= d)), int(sum(j <= d+2))
        L = K[:m, :h]
        Q, R = np.linalg.qr(L, mode='reduced')
        f, y = np.zeros_like(B), np.zeros_like(B)
        f[:h] = np.linalg.lstsq(L, B[:m], rcond=None)[0]
        y[:m] = theta[:m]*(Q@solve(R.T, B[:h]))
        gd = .5-B@y
        ef, ry = K@f-B, K@y-B
        proj = np.zeros_like(B)
        proj[:m] = Q@(Q.T@(theta*u)[:m])
        edge = np.zeros_like(B)
        lo, hi = j == d, j == d+2
        edge[lo] = -K[np.ix_(lo, hi)]@u[hi]
        edge[hi] = K[np.ix_(hi, lo)]@u[lo]
        alt = K@(v*(j <= d))-theta*u
        checks.extend([norm(edge-(K@(u*(j <= d))-B)),
                       abs(B@(f-y)), norm(ry[~((j == d+2) | (j == d+4))]),
                       norm(proj-theta*y), abs(G-gd-(theta*u)@ef),
                       abs(gd-g-(theta*y)@w),
                       max(0., norm(u-y)-norm(alt)),
                       max(0., norm(ef)-norm(edge))])
        # A square solve drops the raising row. Measure that omitted residual.
        hard = np.zeros_like(B)
        hard[:h] = solve(K[:h, :h], B[:h])
        caps = []
        last = j[:h] == d
        for strength in (.3, 3.):
            H = K[:h, :h]+strength*np.diag(last.astype(float))
            sol = solve(H, B[:h])
            rhs = B[:h]-H@u[:h]
            diff = sol-u[:h]
            power = diff@H@diff
            budget = norm(rhs[last])**2/strength
            scalar_bound = (norm(u[:h][last])+norm(rhs[last])/strength)*norm(rhs[last])
            checks.extend([norm(rhs[~last]), max(0., power-budget),
                           max(0., abs(B[:h]@diff)-scalar_bound)])
            # Eliminate in reverse order and compare to independent dense solve.
            cut = H.copy()
            for grade in range(d, 2, -2):
                split = int(sum(j < grade))
                cut = cut[:split, :split]-cut[:split, split:]@solve(
                    cut[split:, split:], cut[split:, :split])
            checks.append(norm(solve(cut, B[:k])-sol[:k]))
            caps.append(dict(strength=strength, reading=.5-B[:h]@sol,
                             power=power, budget=budget, scalar_bound=scalar_bound))
        trials.append(dict(d=d, caps=caps, reading=gd, signed_gap=gd-G, pairing=(theta*y)@w,
                           primal_residual=norm(ef), dual_residual=norm(ry),
                           projection_error=norm(u-y), comparison=norm(alt),
                           square_reading=.5-B@hard,
                           square_kept_residual=norm((K@hard-B)[:h]),
                           square_omitted_residual=norm((K@hard-B)[h:])))
    assert max(checks) < 1.e-9, max(checks)
    return dict(layers=layers, M=1, eps=.2, top=top, order=order, dimension=len(j),
                reference=G, max_check=max(checks), trials=trials)


if __name__ == '__main__':
    rows = [test(n, top, order) for n, top in [(2, 10), (3, 8)] for order in (96, 128)]
    worst = max(abs(a[k]-b[k]) for i in (0, 2)
                for a, b in zip(rows[i]['trials'], rows[i+1]['trials'], strict=True)
                for k in a if k != "caps")
    worst = max(worst, max(abs(a[k]-b[k]) for i in (0, 2)
                for x, y in zip(rows[i]["trials"], rows[i+1]["trials"], strict=True)
                for a, b in zip(x["caps"], y["caps"], strict=True) for k in a))
    assert worst < 1.e-9
    print(json.dumps(dict(max_quadrature_change=worst, cases=rows), indent=2))
