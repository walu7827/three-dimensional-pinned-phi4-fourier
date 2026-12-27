"""Independent well-scaled Gibbs assembly on products of normalized Hermites."""
from functools import lru_cache
from math import factorial, prod, sqrt
import numpy as np


def assemble(N,top,order,eps,K,basis,k, *, with_factor=False):
    scale=.65
    x,w=np.polynomial.hermite.hermgauss(order)
    x*=np.sqrt(2.)
    q=x*scale
    w=w*np.exp((x*x-q*q)/2-eps*q**4/4)
    link=np.exp(-.5*(q[:,None]-q[None,:])**2)
    H=[np.ones_like(x),x]
    for j in range(1,top+2):
        H.append((x*H[-1]-np.sqrt(j)*H[-2])/np.sqrt(j+1))
    @lru_cache(None)
    def loc(pair):
        i,j=pair
        return w*H[i]*H[j]
    @lru_cache(None)
    def left(pairs):
        v=loc(pairs[-1])
        if len(pairs)>1:
            v=v*(left(pairs[:-1])@link)
        return v
    norm=left(((0,0),)*N).sum()
    @lru_cache(None)
    def moment(a,b):
        if a[N:]!=b[N:]:
            return 0.
        return left(tuple((min(i,j),max(i,j)) for i,j in zip(a[:N],b[:N]))).sum()/norm
    def poly(f):
        return [(c,tuple(t.count(j) for j in range(2*N))) for c,t in f]
    rows=list(map(poly,basis))
    def change(t,i,d):
        return t[:i]+(t[i]+d,)+t[i+1:]
    def deriv(f,i):
        for c,t in f:
            if t[i]:
                yield c*sqrt(t[i])/(scale if i<N else 1.),change(t,i,-1)
    def mult(f,i):
        for c,t in f:
            m=c*(scale if i<N else 1.)
            yield m*sqrt(t[i]+1),change(t,i,1)
            if t[i]:
                yield m*sqrt(t[i]),change(t,i,-1)
    def act(f):
        for c,t in f:
            yield c*(t[N]+t[-1]),t
        for i in range(N):
            for c,t in mult(deriv(f,i),N+i):
                yield -c,t
            p=list(deriv(f,N+i))
            for j in range(N):
                if K[i,j]:
                    for c,t in mult(p,j):
                        yield K[i,j]*c,t
            for c,t in mult(mult(mult(p,i),i),i):
                yield eps*c,t
    def gram(right):
        return np.array([[sum(c*d*moment(t,u) for c,t in f for d,u in g)
                          for g in right] for f in rows])
    chol=np.linalg.cholesky(gram(rows))
    U=np.linalg.inv(chol)
    T=U@gram([list(act(f)) for f in rows])@U.T
    zero=(0,)*(2*N)
    b=(U@gram([[(1/sqrt(2),change(zero,N,2)),(-1/sqrt(2),change(zero,2*N-1,2))]]))[:,0]
    assert np.linalg.norm(b[k:])<1.e-11
    b[k:]=0.
    leading=[scale**sum(t[:N])*sqrt(prod(factorial(v) for v in t))
             for f in rows[:k] for _,t in f[:1]]
    result = T,b,chol[:k,:k].T@np.diag(leading)
    return (*result, chol) if with_factor else result
