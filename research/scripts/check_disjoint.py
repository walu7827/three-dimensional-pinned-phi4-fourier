"""Finite checks for Round 90. These are free propagation and algebra, not DC."""
import json
import math
from collections import defaultdict
import numpy as np


def expm(A):
    assert np.linalg.norm(A, np.inf) < 4
    term = np.eye(len(A))
    out = term.copy()
    for k in range(1, 49):
        term = (term @ A)/k
        out += term
    return out


def free(n, per):
    # Periodic transverse directions, normal free ends. Only the p coordinate
    # at the middle site is initially active. Use physical coefficient (m,p).
    N = n+1
    steps = per*n
    weights = np.ones(steps+1)
    weights[[0, -1]] = .5
    weights /= 3*per
    conv = np.convolve(weights, weights)/n
    times = np.arange(len(conv))/(3*per)
    gram = np.zeros((len(conv),)*2)
    autocorr = np.zeros(len(conv))
    I = np.eye(N)
    edge = I[[0, -1]].T @ I[[0, -1]]
    lap = 2*I-edge-np.eye(N,k=1)-np.eye(N,k=-1)
    # Exact multiplicities of all transverse modes, modulo sign and exchange.
    mult = defaultdict(int)
    for i in range(n):
        for j in range(n):
            mult[tuple(sorted([min(i, n-i), min(j, n-j)]))] += 1
    for ij, count in mult.items():
        K = lap+(5-2*np.cos(2*np.pi*np.array(ij)/n).sum())*I
        U = expm(np.block([[0*I, -K], [I, -edge]])/(3*per))
        z = np.empty((len(conv), 2*N))
        z[0] = np.eye(2*N)[N+n//2]
        for h in range(1, len(z)):
            z[h] = U @ z[h-1]
        m, p = z[:, :N], z[:, N:]
        gram += count/n**2*(m @ np.linalg.solve(K, m.T)+p @ p.T)
        autocorr += count/n**2*p[:, n//2]
    assert np.max(abs(autocorr-gram[:, 0])) < 1e-11
    W = np.sqrt(conv)
    mat = gram**3 * W[:, None] * W[None, :]
    val = np.linalg.eigvalsh(mat)[-1]
    return dict(n=n, step=1/(3*per), disjoint=float(val),
                shared_upper=float(conv @ abs(autocorr)**3))


def op(poly, action):
    # Tuple orders: white q,p and black q,p. Coefficients of monomials.
    out = defaultdict(complex)
    for idx, val in poly.items():
        if action == 'up':
            for slot in (1, 3):
                if idx[slot]:
                    v = list(idx)
                    v[slot] -= 1
                    v[2] += 3
                    out[tuple(v)] -= idx[slot]*val
        else:
            for r in range(4):
                if r > idx[0] or 3-r > idx[2]:
                    continue
                white = r == 3
                if (action == 'old') != white:
                    continue
                v = list(idx)
                v[0] -= r
                v[2] -= 3-r
                v[1 if white else 3] += 1
                out[tuple(v)] += (6*math.comb(idx[0],r)*math.comb(idx[2],3-r))*val
    return out


def forget(poly):
    out = defaultdict(complex)
    for (q,p,Q,P), v in poly.items():
        out[q+Q,p+P] += v
    return out


def inner(f,g):
    x, y = forget(f), forget(g)
    return sum(v.conjugate()*y[k]*math.factorial(k[0])*math.factorial(k[1])
               for k,v in x.items())


def add(dst, src, a=1):
    for k,v in src.items():
        dst[k] += a*v


def colors():
    # Generate reachable supports including non-immediate descents.
    rng = np.random.default_rng(9001)
    Y = defaultdict(lambda: defaultdict(complex))
    Y[3,0].update({(q,6-q,0,0): 1. for q in range(7)})
    for d in range(3):
        for k in range(2,6):
            z = Y[k,d]
            for key in z:
                z[key] = (rng.normal()+1j*rng.normal())/math.sqrt(math.factorial(2*k))
            if k < 5:
                add(Y[k+1,d],op(z,'up'))
            if k > 2:
                add(Y[k-1,d+1],op(z,'old'))
    assert not any(op(Y[k,2],'old') for k in range(2,6))
    rows = []
    for a in (.25,.5,1.,1.5,2.):
        Z = defaultdict(lambda: defaultdict(complex))
        E = defaultdict(lambda: defaultdict(complex))
        for (k,d), z in Y.items():
            add(Z[k],z,a**d)
            if d < 2:
                add(E[k],op(z,'old'),a**(d+1))
        up, old, black, wrong = 0j, 0j, 0j, 0j
        for k in range(3,6):
            up += a**k*inner(op(Z[k-1],'up'),Z[k])
            old += a**(k-1)*inner(Z[k-1],E[k])
            black += a**k*inner(Z[k-1],op(Z[k],'black'))
            wrong += a**k*inner(Z[k-1],E[k])
        den = abs(up)+abs(old)+abs(black)
        err = abs(up+old+black)/den
        assert err < 1e-13
        rows.append(dict(a=a, relative_error=err, omit_old=abs(old)/den,
                         wrong_weight=abs(up+wrong+black)/den))
    return rows


if __name__ == '__main__':
    print(json.dumps(dict(free=[free(n, p) for n in (4,8,12,16) for p in (2,4)],
                          colors=colors()), indent=2))
