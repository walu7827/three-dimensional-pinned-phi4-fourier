"""ROUND83. Finite Hartree diagnostic of (2016), not a microscopic DC simulation."""
import json
import numpy as np


def expm(a):
    """Scaling, Taylor at norm < 1/2, squaring. Batched real matrices."""
    d = max(0, int(np.ceil(np.log2(max(1., 2*np.linalg.norm(a, np.inf,
                                                            axis=(-1, -2)).max())))))
    x = a / 2**d
    term = np.broadcast_to(np.eye(x.shape[-1]), x.shape)
    val = term.copy()
    for j in range(1, 22):
        term = (term @ x) / j
        val += term
    for _ in range(d):
        val = val @ val
    return val


def slab(n):
    # g=nu=friction=1, M=n, n*epsilon^2=1.
    m = n+1
    eye = np.eye(m)
    diff = np.diff(eye, axis=0)
    a = 2 - 2*np.cos(2*np.pi*np.arange(n)/n)
    base = diff.T@diff + (1+a[:, None]+a)[..., None, None]*eye
    c = np.zeros(m)
    for _ in range(100):
        k = base + np.diag(3*c/np.sqrt(n))
        new = np.diagonal(np.linalg.inv(k), axis1=-2, axis2=-1).mean((0, 1))
        if np.max(np.abs(new-c)) < 1e-14:
            break
        c = new
    else:
        raise ArithmeticError("Hartree iteration")
    w, v = np.linalg.eigh(k)
    root = (v*np.sqrt(w)[..., None, :])@v.swapaxes(-1, -2)
    gen = np.zeros((n, n, 2*m, 2*m))
    gen[..., :m, m:] = -root
    gen[..., m:, :m] = root
    gen[..., m, m] = gen[..., -1, -1] = -1
    return gen


def diag_shifts(h):
    z = np.fft.ifft2(np.diagonal(h, axis1=-2, axis2=-1), axes=(-3,-2))
    assert np.max(np.abs(z.imag)) < 1e-11
    return z.real


def trace4(h, shifted, independent):
    # Two position energy legs at one point, two arbitrary legs.
    n = h.shape[-3]
    m = h.shape[-1]//2
    v = m*n*n
    d = n*n
    tr = d*diag_shifts(h).sum(-1)
    pair = (diag_shifts(shifted)[..., :m]**2).sum(-1)
    numerator = (pair*tr**2).sum((-2,-1))
    if independent:
        # Direct Fourier sum. The fourth momentum is fixed by the first three.
        b = np.diagonal(shifted, axis1=-2, axis2=-1)[..., :m]
        z = np.trace(h, axis1=-2, axis2=-1)
        total = np.zeros_like(numerator)
        for x, y, u, w, r, s in np.ndindex(*(6*[n])):
            total += ((b[..., x,y,:]*b[..., u,w,:]).sum(-1)*z[..., r,s]
                      *z[..., (-x-u-r)%n, (-y-w-s)%n])
        assert np.allclose(total/d, numerator, rtol=1e-10, atol=1e-11)
    return numerator*d/(2*v)**4


def run(n, gen, h, steps):
    count = n*steps
    dt = 1/steps
    t = np.arange(count+1)*dt
    u = expm(t[:, None,None,None,None]*gen)
    f = expm(h*gen)
    assert np.max(np.abs(u[-1]-u[count//2]@u[count//2])) < 1e-12
    w = np.ones(count+1)/count
    w[[0,-1]] *= .5
    # An equal-time trace with no shift reads exactly 1/(4V).
    v = n*n*(n+1)
    diag = trace4(u, f@u@f.swapaxes(-1,-2), n==2)
    if h == 0:
        assert abs(diag[0]*4*v - 1) < 1e-12
    stat = diag[np.abs(np.subtract.outer(np.arange(count+1), np.arange(count+1)))]
    actual = np.empty_like(stat)
    for i in range(count+1):
        kernel = u[i]@u[:i+1].swapaxes(-1,-2)
        values = trace4(kernel, f@kernel@f.swapaxes(-1,-2), n==2)
        actual[i,:i+1] = values
        actual[:i+1,i] = values
    gap = stat-actual
    minimum = np.linalg.eigvalsh(gap*v)[0]
    assert minimum >= -1e-10
    a, b = [float(n*v*(w@y@w)) for y in (actual, stat)]
    assert 0 < a <= b+1e-12
    return dict(n=n, h=h, dt=dt, nV_initial=a, nV_stationary=b,
                min_eigenvalue_V_gap=float(minimum),
                min_entry_V_gap=float(v*gap.min()))


if __name__ == "__main__":
    rows = []
    for n in (2,4,6):
        gen = slab(n)
        for h in (0., n/2):
            for steps in (4,8,16):
                rows.append(run(n,gen,h,steps))
    print(json.dumps(dict(method="ordered j=4, d=0, zz, transverse sum zero; "
                                "trapezoid on [0,n] divided by n; M=n, g=nu=1, "
                                "n epsilon^2=1, free Hartree slab", results=rows),
                     indent=2, allow_nan=False))
