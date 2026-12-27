"""Exact integer jet identities for (304)-(306), including asymmetric centers.

Jets store derivatives (not Taylor coefficients). Prescribe arbitrary smooth
face position jets and generate the compatible interior jets of the actual
quartic equation. Independently propagate the homogeneous linearization
using its acceleration recurrence. Then reconstruct the exterior from the
two central positions, withholding all higher central derivatives.
"""
from math import comb
from random import Random
import json


def mul(f, g, j):
    return sum(comb(j, k)*f[k]*g[j-k] for k in range(j+1))


def run(n, M, seed):
    rng = Random(seed)
    sample = lambda: rng.randint(-3, 3)
    sites = [(r, i, k) for r in range(n+1) for i in range(M) for k in range(M)]
    depth = lambda r: min(r, n-r)
    def transverse(x):
        r, i, k = x
        return [(r, (i-1)%M, k), (r, (i+1)%M, k),
                (r, i, (k-1)%M), (r, i, (k+1)%M)]
    def nbr(x, dr):
        return (x[0]+dr, *x[1:])
    def normal(x):
        return [nbr(x, dr) for dr in (-1, 1) if 0 <= x[0]+dr <= n]
    def linear(z, x, j):
        return ((7 if depth(x[0]) else 6)*z[x][j]
                - sum(z[y][j] for y in transverse(x)))
    size = 2*n+6
    q = {x: [sample(), sample()] for x in sites}
    y = {x: [sample(), sample()] for x in sites}
    q2 = {x: [] for x in sites}
    for j in range(size-2):
        for x in sites:
            q2[x].append(mul(q[x], q[x], j))
            if depth(x[0]):
                q[x].append(sum(q[z][j] for z in normal(x))-linear(q,x,j)
                            - mul(q2[x], q[x], j))
            else:
                q[x].append(sample())
            y[x].append(sum(y[z][j] for z in normal(x))-linear(y,x,j)
                        - 3*mul(q2[x], y[x], j)
                        - (0 if depth(x[0]) else y[x][j+1]))
    # Only jets available on the stochastic path may enter the reconstruction.
    for x in sites:
        q2[x] = q2[x][:2*depth(x[0])+2]
    a, b = (n-1)//2, (n-1)//2+1
    def reconstruct(end):
        z = {}
        for x in sites:
            r = x[0]
            if r in (a, b):
                known = 2*depth(r)+2
                z[x] = ([0]*known if end else y[x][:known]) + [0]*size
        for first, last, dr in ((a, 0, -1), (b, n, 1)):
            for r in range(first, last, dr):
                for x in sites:
                    if x[0] != r:
                        continue
                    out = nbr(x, dr)
                    z[out] = [z[x][j+2]+linear(z,x,j)+3*mul(q2[x],z[x],j)
                              - z[nbr(x,-dr)][j]
                              for j in range(2*depth(out[0])+3)]
        for x in sites:
            known = 2*depth(x[0])+2
            assert z[x][:known] == ([0]*known if end else y[x][:known])
        # Force in momentum units (sqrt(2) times the Brownian control).
        force = [z[x][2]+linear(z,x,0)+3*q2[x][0]*z[x][0]+z[x][1]
                 -z[normal(x)[0]][0] for x in sites if not depth(x[0])]
        if end:
            assert not any(force)
        return max(map(abs, force))
    start, end = reconstruct(False), reconstruct(True)
    return dict(n=n, M=M, seed=seed, center=[a,b], sites=len(sites),
                checked_initial_derivatives=sum(2*depth(x[0])+2 for x in sites),
                max_initial_force=start, max_final_force=end)


if __name__ == "__main__":
    print(json.dumps([run(n, 3, 3100+n) for n in range(1, 13)], indent=2))
