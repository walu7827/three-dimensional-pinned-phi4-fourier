"""Compare (77) in real space with (78) on a periodic Gaussian cube.

No time limit, energy delta, bath dynamics or nonlinear simulation is used.
All modes are summed. Complex bilinear tests include even and odd parts.
"""
import itertools
import json
import numpy as np
from check_first_collision import branches


def check(m, time, x, clock):
    idx = np.array(list(itertools.product(range(m), repeat=3)))
    k = 2*np.pi*idx/m
    omega = np.sqrt(1+2*(1-np.cos(k)).sum(axis=1))
    f = np.array([branches(s*k[:, 0], omega, clock, x) for s in (1, -1)])
    h = np.array([1+0.23*np.cos(k[:, 1]) + s*(0.7+0.2j)*np.sin(k[:, 0])
                  for s in (1, -1)])
    # Columns for coefficients of q_0, p_0 in the whitened real basis.
    a = np.array([1/omega, np.zeros_like(omega)])
    b = np.array([np.zeros_like(omega), np.ones_like(omega)])
    def apply(g, col):
        avg, diff = (g[0]+g[1])/2, (g[0]-g[1])/2
        return np.array([avg*col[0]+1j*diff*col[1],
                         avg*col[1]-1j*diff*col[0]])
    def propagate(col):
        c, s = np.cos(omega*time), np.sin(omega*time)
        return np.array([c*col[0]-s*col[1], s*col[0]+c*col[1]])
    u, l = propagate(a), propagate(apply(f, b))
    def dots(col, other):
        # First argument a or b is real even in Fourier space.
        return np.fft.ifftn((col*other).sum(axis=0).reshape((m,)*3))
    au, al, bu, bl = dots(a,u), dots(a,l), dots(b,u), dots(b,l)
    hu, hl = dots(a,apply(h,u)), dots(a,apply(h,l))
    # Wick multiplication after direct p differentiation. Two cross pairs,
    # and one leg in each triple paired with the quadratic test.
    direct = np.sum(18*bu*(2*hu*au*al+hl*au**2) + 18*bl*hu*au**2)
    triples = np.indices((m**3,)*3).reshape(3,-1)
    last = (-idx[triples].sum(axis=0)) % m
    legs = np.vstack((triples, last @ np.array([m*m,m,1])))
    om = omega[legs]
    force, derivative, endpoint = 0j, 0j, 0j
    for signs in itertools.product((1,-1), repeat=4):
        sign = np.array(signs)[:,None]
        branch = (1-sign)//2
        weights = sign*om
        phase = weights.sum(axis=0)
        fh = (weights*f[branch,legs]).sum(axis=0)
        ht = h[branch,legs]
        core = (3/32)*np.exp(-1j*time*phase)*fh/np.prod(om**2,axis=0)
        force -= np.mean(core*(weights*ht).sum(axis=0))
        derivative += np.mean(core*phase*ht.sum(axis=0))
        endpoint += np.mean(1j*core*ht.sum(axis=0))
    err = abs(direct-force-derivative)
    assert err < 1e-12 and abs(derivative) > 1e-7
    if time == 0:
        assert abs(endpoint) < 1e-12
    pair = lambda z: [float(z.real), float(z.imag)]
    return dict(m=m,time=time,x=x,clock=clock,direct=pair(direct),
                negative_force=pair(force),derivative=pair(derivative),
                endpoint=pair(endpoint),error=float(err))


if __name__ == '__main__':
    print(json.dumps([check(3,0,0.39,0.43), check(3,1.37,0.39,0.43),
                      check(4,0.83,0.21,-0.71)], indent=2))
