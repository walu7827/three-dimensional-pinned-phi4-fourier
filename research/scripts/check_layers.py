"""Deterministic rational checks for ROUND74_LAYERS, unit time interval."""
from fractions import Fraction as F
from itertools import zip_longest
from math import comb, factorial, sqrt
import json


def plus(*ps):
    return [sum(v) for v in zip_longest(*ps, fillvalue=0)]


def times(a, p):
    return [a*x for x in p]


def mul(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out


def der(p):
    return [i*x for i, x in enumerate(p) if i] or [0]


def right(p):
    high = [-F(x, i+1) for i, x in enumerate(p)]
    return [-sum(high)] + high


def jet(j, i):
    if j < i:
        return 0
    return factorial(j+i)//(factorial(j-i)*factorial(i))


def cutoff(j, n):
    return min(1, max(0, F(6*n-j, 2*n)))


def kernel(n, i):
    # Shifted Legendre without normalization. Include both signs at zero.
    return plus(*([(-1)**(k+i)*cutoff(j, n)*(2*j+1)*jet(j, i)
                   * comb(j, k)*comb(j+k, k) for k in range(j+1)]
                  for j in range(6*n)))


def moment_check():
    n = 5
    count = 0
    for i in range(n):
        p = kernel(n, i)
        for k in range(n+1):
            for j in range(4*n-k+1):
                got = sum(F(c, a+j+1) for a, c in enumerate(p))
                target = factorial(j) if i == j+k else 0
                assert got == target
                count += 1
            p = right(p)
    return count


def energy(n, taper):
    # Normalize by N^2 for the first derivative. Use exact sums before sqrt.
    a = [F(jet(j, 1), n*n)*(cutoff(j, n) if taper else int(j <= 4*n))
         for j in range(6*n+1)]
    unweighted = sum((2*j+1)*x*x for j, x in enumerate(a))
    weighted = sum(F(j+1, 2)*(x-y)**2 for j, (x, y) in enumerate(zip(a, a[1:])))
    assert weighted == unweighted/2-sum((j+1)*x*y for j, (x, y) in enumerate(zip(a, a[1:])))
    return [round(sqrt(unweighted), 5), round(sqrt(weighted), 5)]


def chain(n):
    # Scalar variable-coefficient tangent system. Free ends with face friction.
    # Split between the last left and first right row. Keep the central bond.
    a = (n-1)//2
    b = a+1
    K = [[3+j, F(1+j, 9), F(1, 7)] for j in range(n+1)]
    q = [int(j in (0, a)) for j in range(n+1)]
    p = [int(j in (1, b, n)) for j in range(n+1)]
    coeff = [[x, y] for x, y in zip(q, p)]
    for h in range(2*n+1):
        for j in range(n+1):
            rhs = sum(coeff[k][h] for k in (j-1, j+1) if 0 <= k <= n)
            rhs -= mul(K[j], coeff[j])[h]
            if j in (0, n):
                rhs -= (h+1)*coeff[j][h+1]
            coeff[j].append(F(rhs, (h+2)*(h+1)))
    y = {}
    for j, depth in [(a, a), (b, n-b)]:
        N = 2*depth+2
        w = plus(*(times((-1)**(i+1)*factorial(N-1-i)*coeff[j][N-1-i], kernel(N, i))
                   for i in range(N)))
        for _ in range(N):
            w = times(-1, right(w))
        y[j] = w
    for j, step in [(a, -1), (b, 1)]:
        while j not in (0, n):
            y[j+step] = plus(der(der(y[j])), mul(K[j], y[j]), times(-1, y[j-step]))
            j += step
    for j in range(n+1):
        assert y[j][0] == q[j] and der(y[j])[0] == p[j]
        assert sum(y[j]) == sum(der(y[j])) == 0
        if j not in (0, n):
            residual = plus(der(der(y[j])), mul(K[j], y[j]),
                            times(-1, y[j-1]), times(-1, y[j+1]))
            assert all(x == 0 for x in residual)
    return dict(bonds=n, central=[a, b], endpoint_errors=0, interior_polynomial_errors=0)


if __name__ == "__main__":
    print(json.dumps(dict(scope="finite algebra only", exact_moments=moment_check(),
                          variable_stiffness=[chain(6), chain(7)],
                          columns=["norm(w1)/N^2", "norm(sqrt(t)*w1)/N^2"],
                          kernels=[dict(N=n, tapered=energy(n, True), sharp=energy(n, False))
                                   for n in [8, 32, 128, 512]]), indent=2))
