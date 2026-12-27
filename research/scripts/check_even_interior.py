"""Exact algebra for the resonance obstruction and the Gibbs interior reduction."""
from fractions import Fraction
from math import comb
import json
from check_through_current import add, diff, mul, scale

ONE = {(): 1}


def power(f, d):
    out = ONE
    for _ in range(d):
        out = mul(out, f)
    return out


def act(f, field):
    return add(*(mul(b, diff(f, i)) for i, b in enumerate(field)))


def indices(weights, target, start=0):
    if target == 0:
        yield ()
    for i in range(start, len(weights)):
        if weights[i] <= target:
            for z in indices(weights, target-weights[i], i):
                yield (i,)+z


def rank_test(s, d, split):
    # Compare all energy monomials of degree d modulo the FULL image of T.
    prime = 1000003
    piv = {}

    def insert(f):
        v = {k:a % prime for k,a in f.items() if a % prime}
        while v:
            k = max(v)
            if k not in piv:
                c = pow(v[k], -1, prime)
                piv[k] = {t:c*a % prime for t,a in v.items()}
                return
            c = v[k]
            for t,a in piv[k].items():
                z = (v.get(t,0)-c*a) % prime
                if z:
                    v[t] = z
                else:
                    v.pop(t,None)

    T = [{(i+s,):1} for i in range(s)]+[{(i,i,i):-1} for i in range(s)]
    for z in indices([1]*s+[2]*s,4*d-2):
        insert(act({z:1},T))
    base = len(piv)
    assert base == sum(1 for _ in indices([1]*s+[2]*s,4*d-2))
    E = [{(i,)*4:1,(i+s,)*2:2} for i in range(s)]
    # A connected path, or delete its last bond. Diagonal terms retained.
    lin = [{} for _ in range(s)] + [
        add({(i,):-3}, *({(k,):1} for k in range(s)
                         if abs(k-i)==1 and (not split or max(i,k)<s-1)))
        for i in range(s)]
    for z in indices([1]*s,d):
        f = ONE
        for i in z:
            f = mul(f,E[i])
        insert(act(f,lin))
    defect = len(piv)-base
    survivors = comb(d+s-1,d)-defect
    # Products of sums of energies over components give the matching lower bound.
    assert survivors == (d+1 if split else 1)
    return dict(sites=s,degree=d,split=split,T_rank_mod=base,
                added_rank_mod=defect,survivors=survivors)


def slab(d, energy, marked):
    # M=1. A nontrivial surface divergence trial with an active first layer.
    W = d+2+4*energy+2*marked
    b = W+2
    n = 2*b+5
    N = n+1
    depth = lambda i: min(i%N,n-i%N)
    q = [{(i,):1} for i in range(N)]
    p = [{(N+i,):1} for i in range(N)]
    Kq = [add(scale(3-int(i in (0,n)),q[i]),
              *(scale(-1,q[k]) for k in (i-1,i+1) if 0<=k<N)) for i in range(N)]
    F = [add(k,power(x,3)) for x,k in zip(q,Kq)]
    H4 = add(*(add(scale(2,mul(y,y)),scale(2,mul(x,k)),power(x,4))
               for x,y,k in zip(q,p,Kq)))
    A = lambda f: act(f,p+[scale(-1,g) for g in F])
    def star(i,f):
        return add(mul((F+p)[i],f),scale(-1,diff(f,i)))
    def R(f,r):
        todo = f.copy()
        out = {}
        while todo:
            z,c = todo.popitem()
            if not c:
                continue
            for i in z:
                k = 3 if i<N else 1
                if depth(i)<r and z.count(i)>=k:
                    t = list(z)
                    for _ in range(k):
                        t.remove(i)
                    for v,a in star(i,{tuple(t):c}).items():
                        if v!=z:
                            todo[v] = todo.get(v,0)-a
                    break
            else:
                out[z] = out.get(z,0)+c
        return {z:c for z,c in out.items() if c}

    u = power(q[1],d)
    if marked and not energy:
        u = mul(u,power(q[0],2))
    L = diff(u,1)
    f = mul(add(u,star(0,L),star(N,A(L))),power(H4,energy))
    if marked and energy:
        f = add(f,mul(power(q[0],d+4),H4))
    af = A(f)
    # Exact expectation over the two independent Gaussian face momenta.
    avg = {}
    for z,c in af.items():
        for i in (N,N+n):
            k = z.count(i)
            if k%2:
                c = 0
            for a in range(1,k,2):
                c *= a
        t = tuple(i for i in z if i not in (N,N+n))
        avg[t] = avg.get(t,0)+c
    assert af and not any(avg.values())
    wt = lambda z: len(z)+sum(i>=N for i in z)
    assert max(map(wt,f))==W
    rem = f
    Z = {}
    sizes = []
    for r in range(0,W+1,2):
        assert not R(A(rem),r+1)
        w = W-r
        v = R(rem,r+2)
        # Recover the candidate highest energy polynomial from a single deep p.
        z0 = {}
        for z,c in v.items():
            if wt(z)!=w or any(depth(i)>=r+2 and i!=N+b for i in z):
                continue
            k = z.count(N+b)
            assert k%2==0
            label = tuple(i for i in z if i!=N+b)
            z0 = add(z0,mul({label:Fraction(c,2**(k//2))},power(H4,k//2)))
        Z = add(Z,z0)
        rem = add(v,scale(-1,R(z0,r+2)))
        assert all(wt(z)<=w-2 for z in rem)
        sizes.append(len(z0))
    assert not rem and R(f,b)==R(Z,b)
    i,k = b+1,b+2
    for x,y in [(i,k),(k,i)]:
        assert not R(mul(f,mul(F[x],power(q[y],3))),N)
    # Solve Y_0 g = A f exactly, by descending face velocity powers.
    todo = af.copy()
    g = {}
    while todo:
        z = max(todo,key=lambda z:z.count(N))
        assert N in z
        l = list(z)
        l.remove(N)
        piece = {tuple(l):todo[z]}
        g = add(g,piece)
        todo = add(todo,scale(-1,star(N,piece)))
    assert star(N,g)==af
    # beta_1=1, beta_2=2. Multiply t and both d rows by 2 sqrt(D).
    t,Zforce = {},{}
    for i in range(1,N):
        for k in range(max(0,i-2),i):
            t = add(t,scale(i-k,add(mul(p[i],Kq[k]),scale(-1,mul(p[k],Kq[i])))))
            Zforce = add(Zforce,scale(i-k,add(mul(F[i],power(q[k],3)),
                                             scale(-1,mul(F[k],power(q[i],3))))))
    dp = [add(p[0],p[1],scale(-2,p[2])),add(scale(-1,p[n]),scale(-1,p[n-1]),scale(2,p[n-2]))]
    assert A(t)==add(Zforce,star(N,dp[0]),star(N+n,dp[1]))
    lhs = {}
    for i,h,g0 in [(N,dp[0],g),(N+n,dp[1],{})]:
        lhs = add(lhs,mul(add(diff(f,i),scale(-1,g0)),add(h,scale(-1,diff(t,i)))))
    reduced = R(lhs,N)
    assert reduced==scale(-1,R(mul(f,Zforce),N))
    # A nonzero canonical remainder alone does not prove a nonzero Gibbs mean.
    near = add(mul(F[0],power(q[1],3)),scale(-1,mul(F[1],power(q[0],3))))
    return dict(n=n,d=d,energy=energy,marked=marked,weight=W,terms=len(f),
                removed=sizes,paired_remainder=len(reduced),near_remainder=len(R(mul(f,near),N)))


if __name__ == '__main__':
    ranks = [rank_test(s,d,k) for s,ds in [(2,range(1,7)),(3,range(1,4))]
             for d in ds for k in (False,True)]
    slabs = [slab(d,e,k) for d,e in [(2,0),(4,0),(2,1),(4,1)] for k in (0,1)]
    assert any(x['near_remainder'] for x in slabs)
    print(json.dumps(dict(ranks=ranks,slabs=slabs),indent=2))
