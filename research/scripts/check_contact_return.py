"""Finite auxiliary spectral checks for ROUND84. No sampling or DC fit."""
import json
import numpy as np
from check_return_trace import slab


def freq(n):
    # Bulk self-consistency on (n+1) x n x n as in (28).
    def axis(m):
        return 2-2*np.cos(2*np.pi*np.arange(m)/m)
    d = axis(n)
    lap = axis(n+1)[:,None,None]+d[:,None]+d
    mu2 = 1.
    for _ in range(100):
        new = 1+3/np.sqrt(n)*np.mean(1/(mu2+lap))
        if abs(new-mu2) < 1e-14:
            break
        mu2 = new
    else:
        raise ArithmeticError("bulk self-consistency")
    return mu2, np.sqrt(mu2+axis(2*n)[:,None,None]+d[:,None]+d)


def window(x, n):
    y = np.sort(x.ravel())
    # Two bracketing roundoff conventions, not interval arithmetic.
    def count(tol):
        return int(np.max(np.searchsorted(y,y+2/n+tol,side='right')
                          -np.arange(y.size)))
    lo, hi = count(-1e-12), count(1e-12)
    if n==4:
        exact_grid_check = max(np.count_nonzero((y>=a)&(y<=a+2/n+1e-12)) for a in y)
        assert hi == exact_grid_check
    return lo,hi


def mass(n):
    mu2,w = freq(n)
    values = []
    max_gap = 0
    examples = {}
    for i in range(n+1):
        for a in range(n//2+1):
            for b in range(a+1):
                v = np.roll(w,(i,a,b),axis=(0,1,2))  # w is even
                lo,hi = np.maximum(window(w+v,n),window(w-v,n))
                max_gap = max(max_gap,int(hi-lo))
                m = hi/w.size
                mult = ((1 if i in (0,n) else 2)*(1 if a in (0,n//2) else 2)
                        *(1 if b in (0,n//2) else 2)*(1 if a==b else 2))
                values.extend([m]*mult)
                if (i,a,b)==(0,0,0):
                    assert m==1.
                if (i,a,b) in [(0,0,0),(n,n//2,n//2),(n//2,n//4,n//4)]:
                    examples[str((i,a,b))] = float(m)
    assert len(values)==w.size
    arr = np.array(values)
    return dict(n=n,mu2=float(mu2),max_count_discrepancy=max_gap,
                n_mean=float(n*arr.mean()),n_rms=float(n*np.mean(arr**2)**.5),
                examples=examples)


def traces(n):
    g = slab(n)
    # Damped measures are mixtures of Cauchy laws. Bound the CDF gap at
    # left and right limits of every undamped atom. Between atoms it is monotone.
    dim = 2*(n+1)
    h = (g-g.swapaxes(-1,-2))/2
    atoms = np.linalg.eigvalsh(-1j*h)
    z = np.linalg.eigvals(g)
    assert np.max(z.real)<0
    f = (.5+np.arctan2(atoms[...,None]-z.imag[...,None,:],
                       -z.real[...,None,:])/np.pi).mean(-1)
    err = np.max(np.abs(f[...,None]-(np.arange(dim)[:,None]+[0,1])/dim))*dim
    assert err <= 2+1e-8
    end = 4*n
    d = z[...,None]+z.conj()[...,None,:]
    exact = (np.expm1(end*d)/d).real.mean((-2,-1))
    # Check a maximizing transverse block independently by time quadrature.
    index = np.unravel_index(exact.argmax(),exact.shape)
    quad = []
    for steps in (8,16,32):
        times = np.arange(end*steps+1)/steps
        val = np.abs(np.exp(times[:,None]*z[index]).mean(-1))**2
        quad.append(float((val.sum()-.5*(val[0]+val[-1]))/steps))
    assert abs(quad[-1]-exact.max())<1e-4
    return dict(n=n,dimension_times_CDF_gap=float(err),
                mean_integral=float(exact.mean()),max_integral=float(exact.max()),
                maximizing_transverse_indices=list(map(int,index)),quadrature=quad)


if __name__=='__main__':
    print(json.dumps(dict(model="unit pinning, springs and face friction, M=n, n eps^2=1",
                          mass=[mass(n) for n in (4,8,12,16,20)],
                          trace_duration="4n, quadrature dt=1/8,1/16,1/32",
                          trace=[traces(n) for n in (4,8,12,16,20)]),
                     indent=2,allow_nan=False))
