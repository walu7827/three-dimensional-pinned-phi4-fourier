"""Exact free-slab cross-check of the contour kernel using a separate matrix inverse."""

from fractions import Fraction as F
from itertools import product


def inverse(matrix):
    n = len(matrix)
    a = [row[:] + [F(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        k = next(k for k in range(j, n) if a[k][j])
        a[j], a[k] = a[k], a[j]
        pivot = a[j][j]
        a[j] = [v / pivot for v in a[j]]
        for i in range(n):
            if i != j:
                t = a[i][j]
                a[i] = [v - t * w for v, w in zip(a[i], a[j])]
    return [row[n:] for row in a]


def check(n, z, mass, rho):
    assert rho + 1 / rho == 2 + mass + z**2
    # Open path Laplacian and one inward friction at each end (n >= 1).
    k = [[F(0) for _ in range(n + 1)] for _ in range(n + 1)]
    for i in range(n):
        k[i][i] += 1
        k[i + 1][i + 1] += 1
        k[i][i + 1] -= 1
        k[i + 1][i] -= 1
    for i in range(n + 1):
        k[i][i] += mass + z**2 + z * (i in (0, n))
    g = inverse(k)
    b = 1 - z
    a, refl = 1 - b * rho, b * rho - rho**2
    q = (refl / a) ** 2 * rho ** (2 * n)
    # Explicit free waves, independent of Gaussian elimination.
    def w(j):
        return (a + refl * rho ** (2 * j)) / (1 - rho**2)
    for i, j in product(range(n + 1), repeat=2):
        l, r = sorted((i, j))
        f = rho * (1 - rho**2) * rho ** (r - l) * w(l) * w(n - r) / a**2
        assert g[i][j] == f / (1 - q), (n, z, i, j)
        for order in (0, 1, 3):
            trunc = f * sum(q**p for p in range(order))
            assert g[i][j] - trunc == g[i][j] * q**order, (n, z, i, j, order)
    return (n + 1) ** 2


if __name__ == "__main__":
    # d is nu² in the zero transverse mode with zero nonlinear correction.
    cases = [(F(0), F(9, 4)), (F(1, 2), F(2)), (F(-1, 2), F(2))]
    count = sum(check(n, z, mass, F(1, 4)) for n in (1, 2, 5, 8) for z, mass in cases)
    print(f"Matched {count} exact inverse entries and {3 * count} truncation residuals.")
