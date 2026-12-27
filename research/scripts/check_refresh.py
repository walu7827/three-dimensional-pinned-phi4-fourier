"""Auxiliary harmonic normal chain. Exact cell averaging via block exponentials.
Checks signed expansion about all resets for fixed grid phase (aligned endpoints).
"""
import json
import numpy as np
from numpy.polynomial.legendre import leggauss


def expm(x):
    s=max(0,int(np.ceil(np.log2(max(1.,2*np.linalg.norm(x,1))))))
    a=x/(2**s)
    y=np.eye(len(a))
    for k in range(19,0,-1):
        y=np.eye(len(a))+(a@y)/k
    for _ in range(s):
        y=y@y
    return y


def matrices(n, a):
    # Column covariance perturbation in physical coordinates, L/R source.
    d = n+1
    diff = np.diff(np.eye(d), axis=0)
    K = a*np.eye(d)+diff.T@diff
    gam = np.diag([1.]+[0.]*(d-2)+[1.])
    B = np.block([[np.zeros_like(K),np.eye(d)],[-K,-gam]])
    # Propagate E[(xx^T-E xx^T) A(initial)]. Unit Gibbs velocity variance.
    e = np.eye(2*d)
    p = np.diag(e[d]-e[-1]).ravel()
    r = np.arange(2*d)
    keep = ((r!=d)&(r!=2*d-1)).astype(float)
    proj = np.kron(keep,keep)
    b = len(p)+2
    L = np.zeros((b,b))
    L[:-2,:-2] = np.kron(B,e)+np.kron(e,B)
    L[:-2,-1] = p
    L[-2,:-2] = p/2
    return L,np.diag(np.r_[proj,1.,1.])


def integrate(L,J,H):
    zero=np.zeros_like(L)
    return expm(np.block([[L,J/H],[zero,L]])*H)[:len(L),len(L):]


def coefficients(c,d,N,m):
    # Repeated squaring in truncated polynomials; trace the affine accumulator.
    def mul(v,w):
        return [sum(v[i]@w[k-i] for i in range(k+1)) for k in range(m+1)]
    zero=np.zeros_like(c)
    f=[c,d]+[zero]*(m-1)
    for _ in range(N):
        f=mul(f,f)
    return np.array([x[-2,-1] for x in f])


def test(n,a,H):
    L,J = matrices(n,a)
    E = np.eye(len(L))
    c,d = integrate(L,J,H),integrate(L,E-J,H)
    # Independent quadrature and original evolution check.
    xs,ws = leggauss(80)
    q=sum((w/2)*expm(L*((1-x)*H/2))@J@expm(L*((1+x)*H/2)) for x,w in zip(xs,ws))
    err = max(np.max(abs(q-c)),np.max(abs(c+d-expm(L*H))))
    assert err<1e-10
    rows=[]
    for N in (2,8,16):
        b=(2**N)*H
        raw=expm(b*L)[-2,-1]/b
        # Independent exact triangular integral from the stable covariance block.
        K=L[:-2,:-2]
        t=np.linalg.solve(K,L[:-2,-1])
        direct=L[-2,:-2]@(-t+np.linalg.solve(K,(expm(b*K)-np.eye(len(K)))@t)/b)
        assert abs(raw-direct)<1e-8
        coeff=coefficients(c,d,N,5)/b
        tail=direct-np.cumsum(coeff)
        ratio=2/(H-2)
        bound=1/(2*H*(1-2/H)**2*(1-ratio))*ratio**np.arange(6)
        assert np.all(abs(tail)<bound+1.e-10)
        rows.append(dict(cells=2**N,original=direct,raw_error=raw-direct,
                         coefficients=coeff.tolist(),tail=tail.tolist(),bound=bound.tolist()))
    return dict(n=n,a=a,H=H,cell_max_error=err,rows=rows)


if __name__=='__main__':
    print(json.dumps([test(n,a,h) for n,a in ((2,1.),(3,7.)) for h in (8.,16.)],indent=2))
