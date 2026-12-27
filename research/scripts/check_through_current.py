"""Exact sparse polynomial checks in all physical coordinates. No sampling."""
from collections import defaultdict
from math import comb, factorial
import json


def add(*terms):
    out = defaultdict(int)
    for term in terms:
        for m, c in term.items():
            out[m] += c
    return {m:c for m,c in out.items() if c}


def scale(k, f):
    return {m:k*c for m,c in f.items() if k*c}


def mul(f, g):
    out = defaultdict(int)
    for m,c in f.items():
        for z,d in g.items():
            out[tuple(sorted(m+z))] += c*d
    return {m:c for m,c in out.items() if c}


def diff(f, i):
    out = {}
    for m,c in f.items():
        if i in m:
            k = m.index(i)
            out[m[:k]+m[k+1:]] = m.count(i)*c
    return out


def run(n, eps, M=3):
    D = M*M
    N = (n+1)*D
    q = [{(i,):1} for i in range(N)]
    p = [{(i+N,):1} for i in range(N)]
    def transverse(i):
        r, x = divmod(i,D)
        j,k = divmod(x,M)
        return [r*D+(j+h)%M*M+(k+l)%M for h,l in
                ((1,0),(-1,0),(0,1),(0,-1))]
    def normal(i):
        return [j for j in (i-D,i+D) if 0 <= j < N]
    def linear(i,z):
        return add(scale(5+len(normal(i)),z[i]),
                   *(scale(-1,z[j]) for j in transverse(i)))
    force = [add(linear(i,q), *(scale(-1,q[j]) for j in normal(i)),
                 {(i,i,i):eps}) for i in range(N)]
    drift = p + [scale(-1,f) for f in force]
    def A(f):
        out = defaultdict(int)
        for m,c in f.items():
            for j,i in enumerate(m):
                for z,d in drift[i].items():
                    out[tuple(sorted(m[:j]+m[j+1:]+z))] += c*d
        return {m:c for m,c in out.items() if c}
    def diag(i,y):
        return add(A(A(y[i])),linear(i,y),mul({(i,i):3*eps},y[i]))
    a = (n-1)//2
    b = a+1
    y = {}
    for r in (a,b):
        for i in range(r*D,(r+1)*D):
            y[i] = scale(-1,p[i+D if r<n else i])
    for start, end, step in ((a,0,-1),(b,n,1)):
        for r in range(start,end,step):
            for i in range(r*D,(r+1)*D):
                y[i+step*D] = add(diag(i,y),scale(-1,y[i-step*D]))
    g = [add(diag(i,y),*(scale(-1,y[j]) for j in normal(i))) for i in range(N)]
    assert not any(g[D:n*D])
    def star(i,z):
        return add(mul((force+p)[i],z),scale(-1,diff(z,i)))
    F = add(*(star(i,y[i]) for i in range(N)),
            *(star(i+N,A(y[i])) for i in range(N)))
    assert all(sum(i>=N for i in m)%2 for m in F)
    lhs = A(F)
    rhs = add(*(star(i+N,g[i]) for i in range(N)))
    assert lhs == rhs
    m = a+1
    # Independent single-site ODE derivatives at Q(0)=1, Q'(0)=0.
    u = [1,0]
    for j in range(2*m+1):
        u.append(sum(comb(j,h)*comb(j-h,k)*u[h]*u[k]*u[j-h-k]
                     for h in range(j+1) for k in range(j-h+1)))
    coeff = g[0].get((b*D,)*(2*m)+(b*D+N,),0)
    assert coeff == -(-eps)**m*u[2*m+2]
    assert abs(coeff)*8**m >= factorial(2*m)*eps**m
    if not eps:
        assert all(y[i] == scale(-1,p[i+D if i<n*D else i]) for i in range(N))
        for x in range(D):
            assert g[x] == add(p[x+D],scale(-1,p[x]))
            assert g[n*D+x] == add(p[n*D+x],scale(-1,p[(n-1)*D+x]))
    return dict(n=n, M=M, epsilon=eps, variables=2*N, F_terms=len(F),
                matched_A_F_terms=len(lhs), left_top_coefficient=coeff)


if __name__ == "__main__":
    print(json.dumps([run(n,eps) for n in range(1,6) for eps in (0,1)],indent=2))
