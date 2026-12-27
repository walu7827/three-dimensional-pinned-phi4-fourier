"""Deterministic finite covariance and reflection checks for (1338)–(1356).

Only the harmonic control and auxiliary linear tests are computed here.
Run with OPENBLAS_NUM_THREADS=1. No random inputs or trajectory fitting.
"""
import json
import numpy as np


def filt(theta, a, m):
    lam = a + 2 - 4*np.cos(theta)
    term = np.ones_like(theta)
    series = term.copy()
    for h in range(1, m+1):
        term *= ((2*h-1)/(2*h))*((9-lam)/9)
        series += term
    return 1j*np.sqrt(2)*np.sin(theta)*series/3


def reflection(theta, a, f, D):
    lam = a + 2 - 4*np.cos(theta)
    osc = D*f*f
    return np.imag(np.expm1(1j*theta)*osc) - lam*osc.real/(2*np.sin(theta))


def slab(n, a, extra):
    # Unit friction at both ends. Extra independent diffusion derivative at
    # the far layer n-2 is an algebraic stress test, outside the left strip.
    N = n+1
    I = np.eye(N)
    K = a*I-np.eye(N,k=1)-np.eye(N,k=-1)
    K[0,0] -= 1
    K[-1,-1] -= 1
    G = np.diag([1.]+[0.]*(N-2)+[1.])
    A = np.block([[0*I,I],[-K,-G]])
    source = np.zeros_like(A)
    source[N,N], source[-1,-1], source[-3,-3] = 1., -1., extra
    z, U = np.linalg.eig(A)
    assert np.max(z.real)<0
    V = np.linalg.inv(U)
    d = z[:,None]+z[None,:]
    J = V@source@V.T
    def cov(factor):
        return (U@(J*factor)@U.T).real
    C = cov(-1/d)
    P, R = C[N:,N:], C[N:,:N]
    r = R[0].copy()
    r[0] = 0.
    s = (a+2)*r-2*np.roll(r,1)-2*np.roll(r,-1)
    s[1] += .5
    errs = dict(lyapunov=float(abs(A@C+C@A.T+source).max()),
                flux=abs(.5-P[0,0]+r[1]), layers=0., cuts=0.)
    for i in range(n-4):
        for j in range(i,n-4-i):
            pred = r[i+j+1]-r[i+j]+sum(s[i+j-1-2*h] for h in range(i))
            pred += .5*(i==j==0)
            errs['layers'] = max(errs['layers'],abs(P[i,j]-pred),abs(R[i,j]-r[j-i]))
    H = (a+2)*I-2*np.eye(N,k=1)-2*np.eye(N,k=-1)
    beta = np.zeros(N)
    term = I[:,0]/9
    for _ in range(5):
        beta += term
        term = term-H@term/9
    for b in [1,2,3]:
        read = sum(beta[j-1]*(P[b,b+j-1]-P[b-1,b+j]) for j in range(1,6))
        errs['cuts'] = max(errs['cuts'],abs(read-beta[:5]@s[1:6]))
    theta = 2*np.pi*(np.arange(4096)+.5)/4096
    lam = a+2-4*np.cos(theta)
    odd = 2*r@np.sin(np.outer(np.arange(N),theta))
    E = .5+lam*odd/(2*np.sin(theta))
    f = filt(theta,a,2)
    center = 4
    row = (np.exp(-1j*np.outer(np.arange(N)-center,theta))@f/len(theta)).real
    observed = row@P@row
    bulk = np.mean(abs(f)**2*E)
    osc = np.mean(odd*reflection(theta,a,f,np.exp(2j*center*theta)))
    errs['standing_wave'] = abs(observed-bulk-osc)
    # Compare the triangular-weight difference to independent time quadrature
    # of the covariance response kernel. Time here is physical.
    t, end = 1.3, 8.7
    def area(T):
        return (np.exp(2*T*d)-np.exp(T*d))/(T*d*d)-1/d
    exact = cov(area(end)-area(t))
    nodes, weights = np.polynomial.legendre.leggauss(128)
    direct = np.zeros_like(A)
    for lo, hi in [(t,2*t),(2*t,end),(end,2*end)]:
        for x, w in zip(nodes, weights):
            h = lo+(x+1)*(hi-lo)/2
            F = ((U*np.exp(h*z))@V).real
            val = np.clip(2-h/end,0,1)-np.clip(2-h/t,0,1)
            direct += w*(hi-lo)/2*val*(F@source@F.T)
    errs['delayed'] = abs(exact-direct).max()
    assert max(errs.values()) < 2e-10, errs
    return dict(n=n,a=a,extra=extra,errors=errs,observed=observed,
                bulk=bulk,interference=osc)


def sharp(L, mult):
    # The L2 norm is the worst possible reading over all unit odd rows.
    # Use midpoint nodes, double the mesh, and compare a single depth.
    N = mult*L
    theta = 2*np.pi*(np.arange(N)+.5)/N
    a = 7
    h = np.arange(L)
    x = 17*(h/L-4/15)
    b = np.zeros(N,dtype=complex)
    use = abs(x)<1
    b[2*h[use]] = np.exp(-1/(1-x[use]**2))
    b /= b.sum()
    D = np.fft.ifft(b*np.exp(1j*np.pi*np.arange(N)/N))*N
    f = filt(theta,a,L//40)
    def rms(phase):
        return np.sqrt(np.mean(reflection(theta,a,f,phase)**2))
    avg = rms(D)
    return dict(L=L,nodes=N,smooth=avg,scaled=avg*L**1.5,
                single=rms(np.exp(2j*(4*L//15)*theta)))


if __name__ == '__main__':
    slabs = [slab(n,a,extra) for n in (18,27) for a in (3.,7.,11.)
             for extra in (0.,0.7)]
    waves = [sharp(L,m) for L in (160,320,640,1280) for m in (16,32)]
    assert max(abs(v['interference']) for v in slabs)>1e-7
    for u,v in zip(waves[::2],waves[1::2]):
        assert max(abs(u[k]-v[k]) for k in ('scaled','single')) < 1e-8
    print(json.dumps(dict(slabs=slabs,waves=waves),indent=2,sort_keys=True))
