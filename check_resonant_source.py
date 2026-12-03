"""Deterministic quadrature of (480) per unit ell. No assertion on the DC limit."""
import json
import math
import numpy as np


def symbols(m):
    x = 2*np.pi*np.arange(m)/m
    w1 = np.cos(x)[:,None,None]
    a = 7-2*np.cos(x)[None,:,None]-2*np.cos(x)[None,None,:]
    om2 = a-2*w1
    b = om2*np.sin(x)[:,None,None]/(a+2-4*w1)
    return np.sqrt(om2), b


def time_integral(m, dt, widths):
    # Reconstruct the sum over the omitted frequencies of the last real FFT axis.
    # F0 and F2 are real, F1 is imaginary by oddness. Keep its square's sign.
    om, b = symbols(m)
    weights = np.full(m//2+1,2.)
    weights[0] = 1.
    if m%2 == 0:
        weights[-1] = 1.
    vals = np.zeros((len(widths),2))
    ends = np.ceil(7/(np.array(widths)*dt)).astype(int)
    for j in range(max(ends)+1):
        t = j*dt
        f = np.cos(t*om)/om**2
        f0 = np.fft.rfftn(f,norm='forward').real
        f1 = np.fft.rfftn(f*b,norm='forward').imag
        f2 = np.fft.rfftn(f*b*b,norm='forward').real
        g = f0*f0*weights
        diag = 6*np.sum(g*f0*f2)
        cross = -18*np.sum(g*f1*f1)
        wt = dt*np.exp(-0.5*(np.array(widths)*t)**2)*(j<=ends)
        wt *= np.where((j==0)|(j==ends),0.5,1.)
        vals += wt[:,None]*np.array([diag,cross])
    return [dict(grid=m,dt=dt,width=s,end=float(dt*k),diagonal=float(d),
                 cross=float(c),full=float(d+c)) for s,k,(d,c) in zip(widths,ends,vals)]


def direct(m, width):
    # On a small grid sum all triples, and integrate all 16 signs analytically.
    # After reversing the two outgoing momenta, the 2+2 terms give
    # the regularized 9*pi/16 formula. Other signs are kept separately.
    om,b = symbols(m)
    coords = np.indices((m,m,m)).reshape(3,-1).T
    a,c,d = np.indices((len(coords),)*3).reshape(3,-1)
    last = (-(coords[a]+coords[c]+coords[d])) % m
    ix = np.stack([a,c,d,np.ravel_multi_index(last.T,(m,)*3)])
    w = om.ravel()[ix]
    amp = b.ravel()[ix].sum(axis=0)**2 / np.prod(w*w,axis=0)
    parts = np.zeros(5)
    for signs in np.ndindex((2,)*4):
        e = (2*np.array(signs)-1) @ w
        density = np.exp(-0.5*(e/width)**2)/(np.sqrt(2*np.pi)*width)
        parts[sum(signs)] += 1.5*np.pi/16*np.mean(density*amp)
    # Independently evaluate the two-in, two-out formula in physical momenta.
    exit_k = (coords[a]+coords[c]-coords[d]) % m
    iy = np.stack([a,c,d,np.ravel_multi_index(exit_k.T,(m,)*3)])
    w = om.ravel()[iy]
    signs = np.array([1,1,-1,-1])
    density = np.exp(-0.5*((signs@w)/width)**2)/(np.sqrt(2*np.pi)*width)
    two = 9*np.pi/16*np.mean(density*(signs@b.ravel()[iy])**2/np.prod(w*w,axis=0))
    fft = time_integral(m,0.32,[width])[0]['full']
    assert abs(fft-parts.sum()) < 1e-11 and abs(two-parts[2]) < 1e-13
    return dict(grid=m,width=width,fft=fft,by_positive_sign_count=parts.tolist(),
                direct_two_to_two=float(two))


if __name__ == '__main__':
    rows = []
    for m,dt in [(32,.4),(48,.4),(64,.4),(80,.4),(48,.32)]:
        rows.extend(time_integral(m,dt,[.4,.2,.1,.05]))
    print(json.dumps(dict(kernel='exp(-(width*t)^2/2)',time=rows,
                          direct=[direct(m,.4) for m in (3,4)]),indent=2))
