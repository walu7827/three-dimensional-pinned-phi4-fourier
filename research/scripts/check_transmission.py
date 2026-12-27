"""Exact polynomial checks, pinning, spring and quartic coefficient all one.
No Gibbs samples. A tuple denotes a commutative monomial as a multiset.
"""
from collections import defaultdict
from functools import lru_cache
from math import factorial
import json
from check_through_current import add, scale, mul, diff


def run(n, M, split):
    D = M*M
    N = (n+1)*D
    a = (n-1)//2
    b = a+1
    W = 5+2*a
    def depth(i):
        r = (i % N)//D
        return min(r, n-r)
    def neighbors(i):
        z, x = divmod(i,D)
        r, s = divmod(x,M)
        return ([i+d for d in (-D,D) if 0 <= i+d < N] +
                [z*D+M*((r+dr)%M)+(s+ds)%M for dr,ds in
                 [(1,0),(-1,0),(0,1),(0,-1)]])
    def wt(t):
        return len(t)+sum(x>=N for x in t)
    def top(f,w):
        return {t:c for t,c in f.items() if wt(t)==w}
    Q = [{(i,):1} for i in range(N)]
    P = [{(N+i,):1} for i in range(N)]
    lin = [add(scale(1+len(neighbors(i)),Q[i]),
               *(scale(-1,Q[k]) for k in neighbors(i))) for i in range(N)]
    force = [add(lin[i],{(i,i,i):1}) for i in range(N)]
    drift = P+[scale(-1,h) for h in force]
    unc = P+[{(i,i,i):-1} for i in range(N)]

    def act(f, field=drift):
        out = defaultdict(int)
        for t,c in f.items():
            for j,i in enumerate(t):
                for u,d in field[i].items():
                    out[tuple(sorted(t[:j]+t[j+1:]+u))] += c*d
        return {t:c for t,c in out.items() if c}

    def star(i,f):
        return add(mul((force+P)[i],f),scale(-1,diff(f,i)))

    @lru_cache(None)
    def reduce(t,r,reverse):
        # Modulo outer Gibbs divergences. Check both choices of reduction order.
        for i in sorted(set(t),reverse=reverse):
            if depth(i)>=r:
                continue
            d = 1 if i>=N else 3
            if t.count(i)<d:
                continue
            s = list(t)
            for _ in range(d):
                s.remove(i)
            v = {tuple(s):1}
            z = diff(v,i)
            if i<N:
                z = add(z,scale(-1,mul(lin[i],v)))
            return rem(z,r,reverse)
        return {t:1}

    def rem(f,r,rev=False):
        out = defaultdict(int)
        for t,c in f.items():
            for u,d in reduce(t,r,rev).items():
                out[u] += c*d
        return {t:c for t,c in out.items() if c}

    def leading_source(f,i,deep):
        # Extract q_i^3 with all other variables outside deep set to zero.
        return {tuple(x for x in t if x!=i):c for t,c in f.items()
                if t.count(i)==3 and all(x==i or depth(x)>=deep for x in t)}

    y = [{} for _ in range(N)]
    I, J = a*D,b*D
    assert not split or n%2
    y[I] = scale(-2 if split else -1,P[J])
    y[J] = P[I] if split else {}
    def defect(i):
        return add(act(act(y[i])),mul({(i,i):3},y[i]),
                   scale(1+len(neighbors(i)),y[i]),
                   *(scale(-1,y[k]) for k in neighbors(i)))
    for start,end,step in [(a,0,-1),(b,n,1)]:
        for z in range(start,end,step):
            for i in range(z*D,(z+1)*D):
                y[i+step*D] = defect(i)
    g = [defect(i) for i in range(N)]
    assert not any(g[D:n*D])
    f = add(*(star(i,y[i]) for i in range(N)),
            *(star(i+N,act(y[i])) for i in range(N)))
    af = act(f)
    assert af == add(*(star(i+N,g[i]) for i in range(N)))
    assert max(map(wt,f))==W
    rr = [rem(f,r) for r in range(a+1)]
    for r,h in enumerate(rr):
        assert h==rem(f,r,True)
        assert max(map(wt,h))==W-2*r
        if r<a:
            assert not rem(act(h),r+1)
    central = top(rr[-1],5)
    T = central.get((J,J,J,I+N),0)
    assert T==(3 if split else 1), T
    assert central.get((I,I,I,J+N),0)==-T
    transfer = []
    if a:
        left = leading_source(top(rr[a-1],7),(a-1)*D,a)
        right = leading_source(top(rr[a-1],7),(b+1)*D,a) if split or n%2 else {}
        U = left.get((J,J,J+N),0)
        V = right.get((J,J,I+N),0)
        C = right.get((I,J,J+N),0)
        assert U+V==3*T
        for side,src in [(0,left),(n*D,right)]:
            if not src:
                continue
            z = src
            for k in range(2*a):
                if k==2*a-2:
                    assert z==leading_source(top(f,W),side,a)
                z = act(z,unc)
            out = {tuple(x for x in t if x!=side+N):c
                   for t,c in top(af,W+1).items() if t.count(side+N)==1
                   and all(x==side+N or depth(x)>=a for x in t)}
            assert z==out
        transfer = [U,V,C]
    return dict(n=n,M=M,split=split,weight=W,degree=max(map(len,f)),
                terms=[len(h) for h in rr],central=T,transfer=transfer)


def coefficient(k):
    # Single-site derivatives. Combine two mixed terms so that the first
    # coefficient cancels exactly, then read the surviving position coefficient.
    def A(f):
        return add(mul({(1,):1},diff(f,0)),mul({(0,0,0):-1},diff(f,1)))
    def deriv(f,m):
        for _ in range(m):
            f=A(f)
        return f
    q2={(0,0):1}
    alpha=deriv({(0,0,1):1},k)[(0,)*(k+2)+(1,)]
    beta=deriv(q2,k)[(0,)*(k+2)]
    gamma=deriv(q2,k+1)[(0,)*(k+1)+(1,)]
    assert min(map(abs,[alpha,beta,gamma]))*8**(k//2+1)>=factorial(k)
    v,c=-k,2
    assert not add(scale(v,deriv(q2,k)),scale(k*c,deriv({(0,1):1},k-1)))
    assert c*deriv({(0,1):1},k)[(0,)*(k+1)+(1,)]==gamma
    return [k,alpha,beta,gamma]


if __name__=='__main__':
    rows=[run(n,M,split) for M,last in [(1,9),(3,5)] for n in range(1,last+1)
          for split in ([False,True] if n%2 else [False])]
    print(json.dumps(dict(slabs=rows,coefficients=[coefficient(k) for k in range(2,42,2)]),indent=2))
