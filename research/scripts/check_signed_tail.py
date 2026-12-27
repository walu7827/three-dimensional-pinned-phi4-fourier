"""Exact rational enclosure of (343). No sampling, floating point or dynamics."""
from fractions import Fraction as F
from math import comb
import json


def enclosure(m):
    # Numerators of the coefficients in v_m with denominator 7**(m+1).
    v = [0]*(m+1)
    for j in range(m+1):
        for i in range(j//2+1):
            catalan = comb(2*i, i)//(i+1)
            v[j-2*i] += 7**(m-j)*comb(j, 2*i)*catalan
    v[0] += 7**(m+1)
    # Multiply 1+v_m by w_m and integrate monomials against transverse Haar.
    moment = [0 if j % 2 else comb(j, j//2)**2 for j in range(2*m+1)]
    num = sum(c*9**(m-j)*moment[i+j]
              for i, c in enumerate(v) for j in range(m+1))
    middle = F(num, 2*63**(m+1))
    error = (F(6, 7)**(m+1)+2*F(4, 9)**(m+1))/10
    scale = 10**15
    lo = ((middle-error)*scale)//1
    hi = -((-(middle+error)*scale)//1)
    assert F(lo, scale) <= middle-error <= middle+error <= F(hi, scale)
    return dict(order=m, middle=str(middle), radius=str(error),
                lower=f"0.{lo:015d}", upper=f"0.{hi:015d}")


if __name__ == "__main__":
    rows = [enclosure(m) for m in (48, 96, 192, 240)]
    assert F(rows[-1]["upper"]) < F(69124, 10**6)
    assert F(rows[-1]["lower"]) > F(69123, 10**6)
    assert all(F(b["lower"]) >= F(a["lower"]) and
               F(b["upper"]) <= F(a["upper"]) for a, b in zip(rows, rows[1:]))
    print(json.dumps(rows, indent=2))
