"""Finite sign and taper tests for the interior overlap. No DC extrapolation."""
import json
import numpy as np


def product(order):
    # One bond, unit pinning, one site per layer, true quartic Gibbs.
    eps, tau = .31, .7
    x, w = np.polynomial.legendre.leggauss(order)
    p, v = np.polynomial.hermite_e.hermegauss(7)
    a, b, c, d = np.meshgrid(6*x, 6*x, p, p, indexing='ij', sparse=True)
    wt = np.einsum('i,j,k,l->ijkl', w, w, v, v)
    wt *= np.exp(-.5*(a*a+b*b+(a-b)**2)-eps*(a**4+b**4)/4)
    wt /= wt.sum()
    q = np.array(np.broadcast_arrays(a,b,c,d))
    flow = np.array(np.broadcast_arrays(c,d,b-2*a-eps*a**3,a-2*b-eps*b**3))
    rng = np.random.default_rng(6201)

    def jet(sign):
        mat = rng.normal(size=(4,4))
        mat = (mat+mat.T)/2
        grad = np.einsum('ij,j...->i...',mat,q)
        val = .5*(q*grad).sum(axis=0)+rng.normal()
        k = (q[2:]*grad[2:]).sum(axis=0)-mat[2:,2:].trace()-sign*(flow*grad).sum(axis=0)
        return val,k,grad[2:]

    A,ka,xa = jet(1)
    C,kc,xc = jet(1)
    U,ku,_ = jet(-1)
    V,kv,_ = jet(-1)
    y,ky,xy = jet(1)
    D = (U*C-V*A)/(2*tau)
    J = (U*xc-V*xa)/tau
    E = (ku*C-U*kc-kv*A+V*ka)/(2*tau)
    lhs,face,rem = [float((wt*t).sum()) for t in (D*ky,(J*xy).sum(axis=0),E*y)]
    return dict(order=order,lhs=lhs,face=face,rem=rem,error=abs(lhs-face-rem))


def signs(n,M,eps):
    # Unscaled site coordinates on the actual periodic transverse grid.
    rng = np.random.default_rng(6202+n)
    q,p = rng.normal(size=(2,n+1,M,M))

    def stiffness(u):
        v = u.copy()
        for axis in (1,2):
            v += 2*u-np.roll(u,1,axis)-np.roll(u,-1,axis)
        v[1:] += np.diff(u,axis=0)
        v[:-1] -= np.diff(u,axis=0)
        return v

    beta = np.array([.32,-.08,.013])
    S = sum(t*(np.eye(n+1,k=-j)-np.eye(n+1,k=j)) for j,t in enumerate(beta,1))
    def sk(u):
        return np.einsum('ij,jab->iab',S,u)
    kq = stiffness(q)
    du = kq+eps*q**3
    # Apply K by directional and OU differentiation, independently of the split.
    z = np.sqrt(n)/(2*M)
    kw = z*((du*sk(kq)-p*sk(stiffness(p))).sum()+(p*sk(kq))[[0,-1]].sum())
    dp = sum(t*((p[0]*(p[j-1]-p[j])).sum()-(p[-1]*(p[-j]-p[-1-j])).sum())
             for j,t in enumerate(beta,1))
    dq = -(p*sk(kq))[[0,-1]].sum()
    Y = z*eps*(du*sk(q**3)).sum()
    err = abs(kw+z*(dp+dq)+Y)
    cuts = []
    for s in range(n):
        w = np.where(np.arange(n+1)<=s,.5,-.5)[:,None,None]
        grad = w*(q+eps*q**3)
        for axis in (1,2):
            grad += w*(2*q-np.roll(q,1,axis)-np.roll(q,-1,axis))
        edge = (w[:-1]+w[1:])*.5*np.diff(q,axis=0)
        grad[1:] += edge
        grad[:-1] -= edge
        ham = (p*grad-du*w*p).sum()
        flow = -.5*((p[s]+p[s+1])*(q[s+1]-q[s])).sum()
        cuts.append(abs(ham+flow)*2*z)
    return dict(n=n,M=M,epsilon=eps,Y=float(Y),force_error=float(err),cut_error=float(max(cuts)))


def taper(r):
    # Gaussian periodic one-dimensional N=E(q_i^3 q_j), fixed skew stencil.
    N = 12*r+1
    freq = 2*np.pi*np.arange(N)/N
    cov = np.fft.ifft(1/(3-2*np.cos(freq))).real
    mat = 3*cov[0]*cov[(np.arange(N)[:,None]-np.arange(N))%N]
    depth = np.minimum(np.arange(N),N-1-np.arange(N))
    def norm(b):
        left = b[:,None]*mat
        prod = b[:,None]*(np.roll(left,1,axis=0)-np.roll(left,-1,axis=0))
        return float(np.linalg.norm(.5*(prod+prod.T)))
    return dict(r=r,sharp=norm(depth>r),smooth=norm(np.clip((depth-r)/r,0,1)))


if __name__ == '__main__':
    p = [product(j) for j in (24,48,72,96)]
    s = [signs(n,3,e) for n in (8,17) for e in (0.,.23)]
    b = [taper(r) for r in (4,8,16,32,64)]
    print(json.dumps(dict(product=p,signs=s,taper=b),indent=2))
    assert max(t['error'] for t in p[-2:]) < 1.e-10
    assert abs(p[-2]['lhs']-p[-1]['lhs']) < 1.e-10
    assert max(max(t['force_error'],t['cut_error']) for t in s) < 1.e-10
    assert b[-1]['smooth'] < .35*b[0]['smooth'] and b[-1]['sharp'] > .9*b[0]['sharp']
