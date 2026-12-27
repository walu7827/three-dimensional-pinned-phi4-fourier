"""Exact finite algebra diagnostics for ROUND73_PASSAGE. No trajectory fit."""
from fractions import Fraction as F
from itertools import zip_longest
import json
from math import prod


def add(p, q):
    return [a+b for a, b in zip_longest(p, q, fillvalue=0)]


def scale(c, p):
    return [c*x for x in p]


def mul(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out


def deriv(p):
    return [i*x for i, x in enumerate(p) if i]


def square_norm(p):
    return sum(F(2*x, i+1) for i, x in enumerate(mul(p, p)) if i % 2 == 0)


def time_op(p, sigma):
    for _ in range(2):
        p = add(deriv(p), scale(2*sigma, [0]+p))
    return p


def check(n, sigma):
    # n bonds. Keep the last weight identical when half lengths differ.
    lhs = space = time = F(0)
    lengths = [(n-1)//2, n//2]
    edges = []
    for side, length in enumerate(lengths):
        b = [4*n+side-j for j in range(length)]
        w = [F(prod(b[j:]), n**(n//2)) for j in range(length+1)]
        edges.append(w[-1])
        assert all(w[j]/w[j+1] == b[j] for j in range(length))
        g = [mul([1, 0, -2, 0, 1], [j+1, (-1)**j, side-j, F(1, j+2)])
             for j in range(length+1)]
        for j, x in enumerate(g):
            ahead = scale(b[j], g[j+1]) if j < length else [0]
            back = scale(b[j-1], g[j-1]) if j else [0]
            lhs += square_norm(add(time_op(x, sigma), scale(-1, ahead)))
            lhs -= square_norm(add(time_op(x, -sigma), scale(-1, back)))
            space += ((b[j-1]**2 if j else 0) -
                      (b[j]**2 if j < length else 0))*square_norm(x)
            time -= 16*sigma*square_norm(deriv(x))+64*sigma**3*square_norm([0]+x)
    assert lhs == space+time and time < 0 and edges[0] == edges[1]
    return dict(n=n, sigma=sigma, lengths=lengths, spatial=space, temporal=time,
                residual=lhs-space-time, restored_center_ratio=edges[0]/edges[1])


def shared_center():
    # Both penultimate entries are +1. Outer edge 5, inner edge 4.
    # D takes each next inner value. Its transpose sums at the common center.
    actual = 2*5**2-(4+4)**2
    diagonal_only = 2*(5**2-4**2)
    assert actual < 0 < diagonal_only
    return dict(with_cross_term=actual, ignoring_cross_term=diagonal_only)


def gaussian(p):
    return sum(x*prod(range(1, i, 2)) for i, x in enumerate(p) if i % 2 == 0)


def divergence():
    x = [0, 1]
    v, f = x, mul(x, x)
    div = add(mul(x, v), scale(-1, deriv(v)))
    lhs, rhs = gaussian(mul(deriv(f), v)), gaussian(mul(f, div))
    variance, naive = gaussian(mul(div, div)), gaussian(mul(v, v))
    correction = gaussian(mul(deriv(v), deriv(v)))
    assert gaussian(div) == 0 and lhs == rhs and variance == naive+correction != naive
    return dict(duality=[lhs, rhs], variance=variance, adapted_formula=naive,
                derivative_correction=correction)


if __name__ == "__main__":
    r, a = F(31, 38), F(10, 19)
    assert 2*a == r+F(1, 2)-a/2
    assert 1-a/2+(r-F(1, 2))/4 == r
    assert 2*F(3, 5) == 1+F(1, 2)-F(3, 10)
    result = dict(scope="exact algebra only", split=[check(6, F(1, 7)), check(7, F(2, 3))],
                  shared_center=shared_center(), divergence=divergence())
    print(json.dumps(result, default=str, indent=2))
