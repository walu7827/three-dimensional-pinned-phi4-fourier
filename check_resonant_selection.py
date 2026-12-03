"""Finite checks for geometry, Legendre projection and the maximum Hessian.
Uses numpy only. The stochastic slab experiment is checked separately.
"""
import itertools
import math
import numpy as np


def geometry():
    total = 0
    for n, m in [(2, 2), (5, 2), (8, 3), (13, 1)]:
        sites = list(itertools.product(range(n+1), range(m), range(m)))
        idx = {x:i for i,x in enumerate(sites)}
        g = np.zeros((len(sites),)*2, dtype=np.int64)
        for i, x in enumerate(sites):
            for ax, size in enumerate((n+1, m, m)):
                for direction in (-1, 1):
                    y = list(x)
                    y[ax] += direction
                    if ax == 0 and not 0 <= y[ax] < size:
                        continue
                    y[ax] %= size
                    g[i,idx[tuple(y)]] += 1
        face = [j for j,x in enumerate(sites) if x[0] in (0,n)]
        paths = np.eye(len(sites), dtype=np.int64)[face]
        for r in range(n//2+1):
            keep = [j for j,x in enumerate(sites) if min(x[0],n-x[0]) >= r]
            for f,row in zip(face,paths):
                x = sites[f]
                target = idx[((r if x[0]==0 else n-r),x[1],x[2])]
                assert row[target]==1 and row[keep].sum()==1
                total += 1
            paths = paths @ g
    return total


def projection():
    # g(v)=sum v^4/4. The first two axes have a 2:1 frequency ratio,
    # the third is cold, the fourth is unrestricted. S includes (1,-2,0,0).
    def score(j):
        t = ((2*j[0]+j[1])/17)**(1/3)
        v = np.array([2*t,t,0,j[3]**(1/3)])
        return j@v-(v**4).sum()/4, v
    j = np.array([8.001,.998,.0,1.7])
    b,v = score(j)
    e = np.array([1.,-2.,0.,0.])
    assert abs(v@e)<1e-14 and v[2]==0
    assert abs(score(j+.1*e+np.array([0,0,.2,0]))[0]-b)<1e-14
    fd = np.array([(score(j+1.e-5*x)[0]-score(j-1.e-5*x)[0])/2.e-5
                   for x in np.eye(4)])
    assert max(abs(fd-v))<1e-8
    return float(max(abs(fd-v)))


def tie(count):
    # Independently integrate 1-product(CDF) for the expected maximum,
    # then compare its directional second derivative with (858).
    x,t = np.polynomial.legendre.leggauss(count)
    norm = t@np.exp(-1/(1-x*x))
    def pdf(y):
        return np.exp(-1/np.maximum(1-y*y,1.e-16))/norm
    def cdf(y):
        z = np.clip(y,-1,1)
        return .5*(z+1)*(pdf(.5*(z[...,None]+1)*(x+1)-1)@t)
    w = np.array([5.5,7.0,8.1,11.0])
    v = np.array([2.,-1.,.5,1.7])
    b = 7/8
    def grid(w):
        edges = np.sort(np.r_[w-w**b,w+w**b])
        lengths = np.diff(edges)[:,None]
        y = (edges[:-1,None]+.5*lengths*(x+1)).ravel()
        mass = (.5*lengths*t).ravel()
        z = (y[:,None]-w)/w**b
        return edges[0],mass,z,cdf(z)
    def mean(w):
        lo,m,z,c = grid(w)
        return lo+m@(1-c.prod(axis=1))
    lo,m,z,c = grid(w)
    den = pdf(z)/w**b
    d = (1+b*w**(b-1)*z)*v
    dd = b*(b-1)*w**(b-2)*z*v*v
    def rest(indices):
        return np.delete(c,indices,axis=1).prod(axis=1)
    diag = sum(m@(den[:,i]*dd[:,i]*rest([i])) for i in range(len(w)))
    boundary = sum(m@(den[:,i]*den[:,j]*(d[:,i]-d[:,j])**2*rest([i,j]))
                   for i,j in itertools.combinations(range(len(w)),2))
    h = .003
    fd = (-mean(w+2*h*v)+16*mean(w+h*v)-30*mean(w)+16*mean(w-h*v)-mean(w-2*h*v))/(12*h*h)
    assert abs(diag+boundary-fd)<2.e-8 and boundary>.1
    return [float(a) for a in (diag,boundary,fd)]


if __name__ == '__main__':
    print('face and depth cases',geometry())
    print('projected gradient error',projection())
    a,b = tie(80),tie(128)
    assert abs(sum(a[:2])-sum(b[:2])) < 1.e-10
    print('diagonal, boundary and independent finite difference',a,b)
