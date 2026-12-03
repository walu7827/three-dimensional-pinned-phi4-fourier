"""Finite periodic tensor checks and a rounded resonance. No microscopic DC fit."""
import json
import numpy as np
from itertools import product


def tensor(N, M, eps, h, order):
    # Compare a single spatial modulation with the direct real Wick contraction.
    shape = np.array([N, M, M])
    loc = np.array(list(np.ndindex(*shape)))
    V = len(loc)
    k = 2*np.pi*loc/shape
    F = np.exp(-1j*k@loc.T)/np.sqrt(V)
    bare2 = 7-2*np.cos(k).sum(axis=1)
    shift = 0.
    for _ in range(40):
        shift = 3*eps*np.mean(1/(bare2+shift))
    om = np.sqrt(bare2+shift)
    # B=-S K0/2, lower first subdiagonal positive in S, periodic.
    sym = 1j*np.sin(k[:,0])*bare2
    B = (F.conj().T @ (sym[:,None]*F)).real
    w = 1+.6*np.cos(2*np.pi*loc[:,0]/N)
    x,a = np.polynomial.legendre.leggauss(order)
    chi = np.exp(-1/(1-x*x))
    weights = a*chi
    weights /= weights.sum()
    times = h*(.5+.32*x)
    def cov(t, deriv=False):
        val = (-np.sin(om*t)/om if deriv else np.cos(om*t)/om**2)
        return (F.conj().T @ (val[:,None]*F)).real
    def wick(t,deriv=False):
        C = cov(t)
        def form(a,b,c,d):
            return w @ (6*a*b*c*(B@d@B.T)+18*a*b*(B@c)*(d@B.T)) @ w
        if not deriv:
            return form(C,C,C,C)
        d = cov(t,True)
        return sum(form(*[d if i==j else C for i in range(4)]) for j in range(4))
    # st=negative gives same-direction norm, positive the reversed pairing.
    real = [sum(wa*wb*wick(ta+st*tb) for ta,wa in zip(times,weights)
                for tb,wb in zip(times,weights)) for st in (-1,1)]
    real += [sum(wa*wick(ta,True) for ta,wa in zip(times,weights))]
    # Sum all ordered quadruples on each of the three possible total momenta.
    # Tabulate the smooth Fourier multiplier by Chebyshev interpolation.
    signs = np.array(list(product((-1,1),repeat=4)))
    limit = 4*om.max()
    fun = lambda y: np.exp(1j*limit*y[:,None]*times) @ weights
    coef = np.polynomial.chebyshev.chebinterpolate(fun,96)
    ii = np.array(list(np.ndindex(V,V,V)))
    spectral = np.zeros(3)
    for m,amp in ((0,1.),(1,.3),(-1,.3)):
        rem = ([m,0,0]-loc[ii].sum(axis=1))%shape
        jj = np.column_stack((ii,np.ravel_multi_index(rem.T,shape)))
        freq = om[jj] @ signs.T
        W = (24/16)*(amp/V)**2*abs(sym[jj].mean(axis=1))**2/np.prod(om[jj]**2,axis=1)
        z = np.polynomial.chebyshev.chebval(freq/limit,coef)
        spectral += [W @ t.sum(axis=1) for t in
                     (abs(z)**2,(z*z).real,(1j*freq*z).real)]
    err = np.max(abs(spectral-real))/max(abs(np.array(real)))
    assert err < 5.e-11
    return dict(N=N,M=M,eps=eps,h=h,order=order,shift=shift,real=real,
                spectral=spectral.tolist(),relative_error=float(err))


def rounded(N):
    # True finite torus scalar fixed point via Laplace integral and 1D heat trace.
    n = N-1
    eps = 1/np.sqrt(n)
    k = np.arange(N)*2*np.pi/N
    def solve(order):
        x,w = np.polynomial.legendre.leggauss(order)
        t = 24*(x+1)
        trace = np.exp(-t[:,None]*(2-2*np.cos(k))).mean(axis=1)
        shift = 0.
        for _ in range(24):
            shift = 3*eps*(24*w @ (np.exp(-(1+shift)*t)*trace**3))
        return shift
    d = solve(192)
    assert abs(d-solve(144)) < 1.e-11
    y = ((np.sqrt(2+d)+np.sqrt(6+d))/2)**2-3-d
    phi = np.arccos(1-y/2)
    theta,phi = np.rint(np.array([np.pi/3,phi])*N/(2*np.pi))*2*np.pi/N
    x,y = 2-2*np.cos([theta,phi])
    def gap(a):
        return np.sqrt(1+x+a)+np.sqrt(5+x+a)-2*np.sqrt(3+y+a)
    return dict(N=N,shift=float(d),n_Hartree=float(n*gap(d)),n_bare=float(n*gap(0)),
                sqrt_n_shift_of_gap=float(np.sqrt(n)*(gap(d)-gap(0))))


def profile(order, cutoff):
    # Odd annulus weight i*theta, convention phi(u)=int rho(s)exp(i*s*u) ds.
    # Compute the half-line difference independently by sine inversion.
    x,w = np.polynomial.legendre.leggauss(order)
    u = .75+.25*x
    weights = .25*w*np.exp(-1/(1-x*x))
    weights *= np.pi/(2*np.sum(weights/u))
    # Explicit sign check, invert both the positive and negative frequencies.
    j,b = np.polynomial.legendre.leggauss(16)
    s = (np.arange(cutoff)[:,None]+.5*(1+j)).ravel()
    ds = np.tile(.5*b,cutoff)
    m = (1j*np.exp(-1j*np.outer(s,u))@weights).real/np.pi
    return dict(order=order,cutoff=cutoff,half_difference=float(2*(m@ds)))


if __name__ == '__main__':
    tests = [tensor(5,2,.24,h,j) for h in (1.,3.) for j in (24,48,80)]
    out = [rounded(m) for m in (256,1024,4096,16384,65536)]
    profiles = [profile(j,r) for j in (160,256) for r in (16,64,256,512)]
    print(json.dumps(dict(tensor=tests,rounded=out,profiles=profiles),indent=2))
    assert abs(profiles[-1]['half_difference']-1) < 1.e-5
    assert abs(profiles[-5]['half_difference']-profiles[-1]['half_difference']) < 1.e-8
