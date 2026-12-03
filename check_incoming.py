"""Finite tests of the cut matrix, the face weights, and the limiting energy algebra."""
import json
import numpy as np
from check_crossing_tail import velocities, exponential


def cut(n, M, seed):
    # Check the entire symmetric matrix, including both external rows.
    I = np.eye(M)
    shift = np.roll(I,1,axis=0)
    Kperp = 4*np.eye(M*M)-np.kron(shift+shift.T,I)-np.kron(I,shift+shift.T)
    diff = np.diff(np.eye(n+1),axis=0)
    K = np.kron(np.eye(n+1),np.eye(M*M)+Kperp)+np.kron(diff.T@diff,np.eye(M*M))
    rng = np.random.default_rng(seed)
    beta = []
    for _ in range(4):
        a,b,c,d = rng.standard_normal(4)
        beta.append(a*np.eye(M*M)+b*np.kron(shift+shift.T,I)+c*np.kron(I,shift+shift.T)
                    +d*np.kron(shift+shift.T,shift+shift.T))
    raw = sum(np.kron(np.eye(n+1,k=-l)-np.eye(n+1,k=l),B)
              for l,B in enumerate(beta,1))
    errors = []
    for r in range(1,n//3+1):
        ix = np.arange(n+1)
        mask = np.repeat((ix>=r)&(ix<=n-r),M*M)
        S = mask[:,None]*raw*mask
        F = np.zeros_like(S).reshape(n+1,M*M,n+1,M*M)
        for l,B in enumerate(beta,1):
            F[r,:,r+l-1,:] += B
            F[r-1,:,r+l,:] -= B
        Q = (F-F[::-1,:,::-1,:]).reshape(K.shape)
        errors.append(float(np.max(abs(S@K-K@S-Q-Q.T))))
    assert max(errors)<1.e-11
    return dict(n=n,M=M,seed=seed,errors=errors)


def face(a):
    # Cosine polynomial g=0.2+0.7 cos(theta)-0.3 cos(2theta).
    m = 96
    K = a*np.eye(m)-np.eye(m,k=1)-np.eye(m,k=-1)
    K[0,0] -= 1
    P = (a*np.eye(m)-K)/2
    row = 2*(.5*np.eye(m)+.7*P-.6*P@P)[:,0]
    d = -np.diff(np.eye(m),axis=0)
    beta = np.linalg.solve(K[1:,1:]+d@d.T,d@row)
    c = K@np.r_[0,beta]
    theta = (np.arange(137)+.5)*np.pi/137
    got = (a+2-4*np.cos(theta))*(np.sin(np.outer(theta,np.arange(1,m)))@beta)/(2*np.sin(theta))
    want = .2+.7*np.cos(theta)-.3*np.cos(2*theta)
    err = max(np.max(abs(got-want)),np.max(abs(c[1:]-d@(row-d.T@beta))))
    assert err<1.e-11
    return dict(a=a,error=float(err))


def energy(shape,width,L,order):
    v,R,_,r,A = velocities(shape,width)
    # Restore both prescribed null vectors on this auxiliary grid after mollification.
    k = (np.indices(shape).reshape(3,-1).T+[.5,0,0])*2*np.pi/np.asarray(shape)
    m = len(v)
    ker = np.column_stack((np.ones(m),1/np.sqrt(7-2*np.cos(k).sum(axis=1))))
    U = np.linalg.qr(ker)[0]
    P = np.eye(m)-U@U.T
    A = P@A@P
    A = (A+A.T)/2
    val,V = np.linalg.eigh(A)
    assert max(abs(val[:2]))<1.e-10 and val[2]>1.e-8
    root = (V[:,2:]*np.sqrt(val[2:]))@V[:,2:].T
    inv = (V[:,2:]/np.sqrt(val[2:]))@V[:,2:].T
    B = -A/v[:,None]
    F = np.eye(m)-R[:,None]*np.eye(m)[r]
    F[v<0] = F[v<0]@exponential(L*B)
    H = np.linalg.solve(F,.5*np.sign(v)*(1-R))
    w = abs(v)*(1-R)/(1+R)
    free = .5*w.mean()
    G = np.mean(v*H)
    # Test two solution parities and an independent graph function with both parities.
    freq = np.cos(k[:,0])
    odd = np.sin(k[:,0])
    def rows(x):
        h = exponential(x*B)@H
        dh = B@h
        def split(t): return np.array([.5*(t+t[r]),.5*(t-t[r])])
        return (np.vstack((split(h),(1-2*x/L)*freq+odd)),
                np.vstack((split(dh),-2*freq/L)))
    left,_ = rows(0)
    even = (left+left[:,r])/2
    oddL = left-even
    t,j = (even*w).mean(axis=1),(oddL*v).mean(axis=1)
    incoming = (left-R*left[:,r])*(v+w)*(v>0)
    J = np.sqrt(2*w)*(even+v/w*oddL)
    N = 2*((even*w)@even.T+(oddL*v*v/w)@oddL.T)/m
    total = J@J.T/m
    x,wt = np.polynomial.legendre.leggauss(order)
    for s,h in zip((x+1)*L/2,wt*L/2):
        d,dx = rows(s)
        assert np.max(abs((v*dx)@U)) < 1.e-9
        p,q = d@root,(v*dx)@inv
        N += h*(p@p.T+q@q.T)/m
        total += h*((p+q)@(p+q).T)/m
    errs = [np.max(abs(N-total)),np.max(abs(t-N[0])),np.max(abs(j-N[1])),
            abs(N[0,0]-free+G),abs(N[1,1]-G),np.max(abs(incoming.mean(axis=1)-t-j))]
    assert max(errs)<1.e-9
    return dict(shape=shape,width=width,L=L,order=order,free=float(free),G=float(G),
                t=t.tolist(),j=j.tolist(),error=float(max(errs)))


def streaming(N):
    # One periodic interior Fourier shift for xi=cos(2*pi*x), unit length.
    k = 2*np.pi*np.arange(N)/N
    kp = k+2*np.pi/N
    mid = (k+kp)/2
    om = lambda q: np.sqrt(5-2*np.cos(q))
    g = lambda q: .2+.7*np.cos(q)-.3*np.cos(2*q)
    P = (g(k)+g(kp))/4
    S = -2j*(np.sin(k)+np.sin(kp))/4
    delta = om(kp)**2-om(k)**2
    # Project the full two by two Hessian block on (1,-i)/sqrt(2).
    def project(H):
        e = np.array([1,-1j])/np.sqrt(2)
        return np.einsum('a,abj,b->j',e.conj(),H,e)
    zero = np.zeros(N)
    even = project([[zero,N*delta*P/(2*om(kp))],[-N*delta*P/(2*om(k)),zero]])
    odd = project([[zero,zero],[zero,N*delta*S/2]])
    scale = -1j*np.pi*np.sin(mid)/om(mid)
    return dict(N=N,even=float(np.max(abs(even-scale*g(mid)))),
                odd=float(np.max(abs(odd-scale*om(mid)*np.sin(mid)))))


if __name__ == '__main__':
    s = [streaming(n) for n in (32,64,128,256)]
    assert all(s[-1][k]<s[0][k]/60 for k in ('even','odd'))
    out = dict(streaming=s,cuts=[cut(n,3,6400+n) for n in (14,23)],
               faces=[face(a) for a in (3,5,11)],
               energy=[energy(shape,.25,L,j) for shape in ((4,3,3),(6,3,3))
                       for L in (1.,5.) for j in (24,48)])
    print(json.dumps(out,indent=2))
