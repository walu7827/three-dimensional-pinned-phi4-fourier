"""R152. Open harmonic three-position kernel. Deterministic, no DC extrapolation.
Run with one BLAS thread. stdout is the complete JSON result.
"""
import json
import numpy as np


def board(n, m):
    # Unit pinning, free axial ends, periodic transverse bonds, eps=n^(-1/2).
    N = n + 1
    b = np.diff(np.eye(N), axis=0)
    modes = np.indices((m, m)).reshape(2, -1).T
    pin = 1 + (2 - 2*np.cos(2*np.pi*modes/m)).sum(axis=1)
    base = b.T@b + pin[:, None, None]*np.eye(N)
    c = np.zeros(N)
    for _ in range(200):
        k = base + 3/np.sqrt(n)*np.diag(c)
        target = np.linalg.inv(k).diagonal(axis1=1, axis2=2).mean(axis=0)
        err = float(abs(target-c).max())
        if err < 1.e-14:
            break
        c = (target+c)/2
    assert err < 1.e-14
    friction = np.diag([1.] + [0.]*(N-2) + [1.])
    zero = np.zeros((N,N))
    eig = [np.linalg.eig(np.block([[zero,np.eye(N)],[-a,-friction]])) for a in k]
    left = np.array([v[:N] for _,v in eig])
    right = np.array([np.linalg.inv(v)[:,:N]@np.linalg.inv(a) for (_,v),a in zip(eig,k)])
    lam = np.array([l for l,_ in eig])

    def propagator(t):
        z = (left*np.exp(t*lam)[:,None,:])@right
        assert abs(z.imag).max() < 1.e-10
        return z.real.reshape(m,m,N,N)

    return propagator, err, float(abs(propagator(0).reshape(k.shape)-np.linalg.inv(k)).max())


def trial(n,m):
    H, fixed, zero = board(n,m)
    # Maximize a positive quadratic time integral over arbitrary masks of size r.
    # At mother momentum 0, the test is a normalized uniform axial column.
    # Each restricted single-mode integral is computed before sorting.
    N = n+1
    sizes = sorted(set([1, m, max(1,m*m//4), m*m]))
    samples = []
    worst = 0.
    for order in (48,96):
        nodes, weights = np.polynomial.legendre.leggauss(order)
        score = np.zeros((m,m))
        for x,w in zip(nodes,weights):
            t = n*(1+x)/2
            h = H(t)
            pair = np.fft.ifft2(np.fft.fft2(h,axes=(0,1))**2,axes=(0,1)).real/m**2
            per = (h*pair).sum(axis=(-2,-1))/(N*m*m)  # axial average, even modes
            score += w*n*(1-t/n)*per  # 2 int_0^n (1-t/n) kernel dt
            # Off-center mask and mother check, including complex physical rows.
            mask = np.zeros((m,m))
            mask[1%m,:] = 1.
            mask[0,0] = 1.
            realspace = np.fft.ifft2(h,axes=(0,1))
            restricted = np.fft.ifft2(h*mask[:,:,None,None],axes=(0,1))
            phys = np.fft.fft2(restricted*realspace**2,axes=(0,1))[1%m,0]
            direct = (h*mask[:,:,None,None]*np.roll(pair[(-np.arange(m))%m][:,(-np.arange(m))%m],1,axis=0)).mean(axis=(0,1))
            worst = max(worst,float(abs(phys-direct).max()))
        assert score.min() > -1.e-10
        desc = np.sort(score.ravel())[::-1].cumsum()
        samples.append(dict(order=order,total=float(desc[-1]),
                            largest_mass_share={str(r):float(desc[r-1]/desc[-1]) for r in sizes}))
    assert worst < 1.e-11 and zero < 1.e-10
    return dict(n=n,M=m,fixed_point_error=fixed,initial_error=zero,
                max_convolution_error=worst,samples=samples)


if __name__ == '__main__':
    print(json.dumps(dict(model='open Hartree three-position kernel only',
                          normalization='unit axial column, mother zero, eps=n^(-1/2), unit baths',
                          boards=[trial(n,n) for n in (3,5,8,12)]),indent=2))
