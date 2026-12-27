"""Exact half-space contact bound and finite Hankel algebra, integer arithmetic."""
from math import comb
from fractions import Fraction as F
import json


def bound(m):
    # L=9I-adjacency. Normal edges have weight 2, transverse edges weight 1.
    # A closed normal walk starting at site 1 stays in the half-line.
    steps = [sum(comb(2*j, 2*i)*(comb(2*i, i)//(i+1))*4**i
                 *comb(2*j-2*i,j-i)**2 for i in range(j+1))
             for j in range(m+1)]
    lower = sum(F(c, 2*9**(2*j+1)) for j,c in enumerate(steps))
    upper = lower + F(1,18)*F(8,9)**(2*m+2)/(1-F(8,9)**2)
    scale = 10**15
    lo = (lower*scale)//1
    hi = -((-upper*scale)//1)
    assert F(lo,scale) <= lower <= upper <= F(hi,scale)
    return dict(last_length=2*m, numerator=lower.numerator, denominator=lower.denominator,
                lower=f"0.{lo:015d}", upper=f"0.{hi:015d}")


def mv(A, v):
    return [sum(x*y for x,y in zip(row,v)) for row in A]


def dot(u,v):
    return sum(a*b for a,b in zip(u,v))


def algebra(a, m):
    # Exact finite approximation to beta, denominator h, with room beyond support.
    n = 2*m+10
    K = [[(a-int(i in (0,n)) if i==j else -int(abs(i-j)==1))
          for j in range(n+1)] for i in range(n+1)]
    d = lambda x: [l-r for l,r in zip(x,x[1:])]
    dt = lambda x: [l-r for l,r in zip(x+[0],[0]+x)]
    L = lambda x: [v+w for v,w in zip(mv(K,[0]+x)[1:],d(dt(x)))]
    e = [1]+[0]*(n-1)
    term, b = e, e
    for j in range(m):
        term = [9*x-y for x,y in zip(term,L(term))]
        b = [9*x+y for x,y in zip(b,term)]
    h = 9**(m+1)
    A = [h*x-y for x,y in zip(e+[0],dt(b))]
    c = [-b[0]]+d(A)
    P = [A[i:]+[0]*i for i in range(n+1)]
    Q = [mv(K,row) for row in P]
    Q[0] = [x+y for x,y in zip(Q[0],c)]
    assert Q == [list(row) for row in zip(*Q)]
    assert [x-y for x,y in zip(c,mv(K,[0]+b))] == [0]+[h*x-y for x,y in zip(e,L(b))]
    assert dot(dt(b),dt(b))+dot([0]+b,mv(K,[0]+b)) == dot(b,L(b))
    # Normal free-to-Dirichlet intertwining on the retained strip.
    x = [i*i-4*i+7 for i in range(n+1)]
    assert d(mv(K,x))[:-1] == mv(K,[0]+d(x))[1:-1]
    return 1


if __name__ == "__main__":
    print(json.dumps(dict(integer_matrix_checks=sum(algebra(a,m)
        for a in range(3,12) for m in (0,1,3,8,16)),
        enclosures=[bound(k) for k in (16,64,160)]),indent=2))
