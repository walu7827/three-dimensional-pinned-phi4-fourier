"""Check the transverse contraction in (7) in position and Fourier coordinates.

This uses scalar test kernels on a tiny torus. It checks the momentum routing
and the single area normalization, not a bound for Hartree propagators.
"""
from itertools import product
from math import cos, pi, isclose


def check_routing(m=3):
    group = list(product(range(m), repeat=2))
    size = len(group)

    def add(a, b):
        return tuple((x + y) % m for x, y in zip(a, b))

    def sub(a, b):
        return tuple((x - y) % m for x, y in zip(a, b))

    def character(k, x):
        return cos(2 * pi * sum(i*j for i, j in zip(k, x)) / m)

    # The first six kernels run along the two directed rails. The last
    # two are bubbles transferring u from j' to i and v from i' to j.
    hats = [{k: 1.1 + 0.2 * character(k, (e+1, 1))
                  + 0.1 * character(k, (1, e+2)) for k in group}
            for e in range(8)]
    for k in group:
        if k[0] == 0:
            hats[0][k] = 0.0
    kernels = [{x: sum(row[k] * character(k, x) for k in group) / size
                for x in group} for row in hats]
    b = (0, 0)  # translation invariance implements the sum over b / area
    diffs = {(x, y): sub(x, y) for x in group for y in group}
    site = 0.0
    for i, j, ip, jp, d in product(group, repeat=5):
        edges = ((i,b),(j,i),(d,j),(ip,b),(jp,ip),(d,jp),(i,jp),(j,ip))
        term = 1.0
        for row, edge in zip(kernels, edges):
            term *= row[diffs[edge]]
        site += term
    fourier = 0.0
    for p, u, v in product(group, repeat=3):
        out = add(add(p,u),v)
        edges = (p,add(p,u),out,p,add(p,v),out,u,v)
        term = 1.0
        for row, k in zip(hats, edges):
            term *= row[k]
        fourier += term / size**3
    assert isclose(site, fourier, rel_tol=1e-11, abs_tol=1e-12)
    print(f"transverse graph M={m}: position={site:.10f}, Fourier={fourier:.10f}")


def check_flat_line(m):
    line = [(j, (m//2-j) % m) for j in range(m)]
    p = line[m//4]
    for k, h in product(line, repeat=2):
        result = tuple((a+b-c) % m for a,b,c in zip(k,h,p))
        assert sum(result) % m == m//2
    beta = 1/m
    lower = beta * len(line)**2 / (m**4 * beta**3)
    assert isclose(lower, 1.0)
    print(f"flat line M={m}: {m*m} resonant pairs, beta I >= {lower:g}")


if __name__ == "__main__":
    check_routing()
    for width in (8, 16, 32, 64):
        check_flat_line(width)
