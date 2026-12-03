"""Independent even-field and odd-flux calculations on finite surrogate spaces.

The spectrum and wall below are deliberately synthetic. No MD or numerical
estimate of a coefficient of the cubic lattice is produced by this test.
"""
import numpy as np


def functions(A, f):
    d, U = np.linalg.eigh(A)
    return (U * f(d)) @ U.T


def end_cost(D, A, h, free):
    # Minimize integral y'Dy' + yAy with a prescribed left trace.
    S = functions(D, np.sqrt)
    I = np.linalg.inv(S)

    def rate(d):
        if free:
            assert d.min() > 0
            return np.sqrt(d) * np.tanh(h * np.sqrt(d))
        out = np.full_like(d, 1 / h)
        mask = d > 1e-10
        r = np.sqrt(d[mask])
        out[mask] = r / np.tanh(h * r)
        return out

    return S @ functions(I @ A @ I, rate) @ S


def run(seed, decoupled=False):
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
        T = end_cost(L, Z.T @ B @ Z, h, True)
        return U.T @ (W - W @ Z @ np.linalg.solve(T + Z.T @ W @ Z, Z.T @ W)) @ U

    def resistance(length):
        H = end_cost(D, A, length / 2, False)
        t = C[:, 0] / 2
        x = np.linalg.solve(wall + H, wall @ t)
        return 1 / (2 * (x @ H @ x + (t - x) @ wall @ (t - x)))

    limit = contact(np.inf)
    R = 2 * (a @ limit @ a)
    Xi = 4 * (limit[1] @ a)**2 / m
    if decoupled:
        assert Xi < 1e-24
    else:
        assert Xi > 1e-6
    prev = 2 / wall.sum()
    worst = 0.
    for length in np.geomspace(.05, 80, 39):
        F = contact(length / 2)
        prediction = 2 * (a @ F @ a) - 4 * (F[1] @ a)**2 / (length * m + 2 * F[1, 1])
        measured = resistance(length) - length / K
        worst = max(worst, abs(prediction - measured))
        assert prev - 1e-9 <= measured <= R + 1e-9
        prev = measured
    assert worst < 1e-9

    def delta(length):
        return 4 * length / 3 * (3 * resistance(2*length)
                                 - 2 * resistance(length) - resistance(4*length))

    # Cancel the next inverse-length error and compare to the half-space pairing.
    extrapolated = 2 * delta(400) - delta(200)
    assert abs(extrapolated - Xi) < 3e-3 * max(1., Xi), (extrapolated, Xi)
    return worst


if __name__ == "__main__":
    errors = [run(seed, case) for seed in (2, 7, 31) for case in (True, False)]
    print("Six surrogate spaces, 234 thickness checks. Max absolute disagreement",
          f"{max(errors):.3g}. Three-thickness and zero-coupling tests passed.")
