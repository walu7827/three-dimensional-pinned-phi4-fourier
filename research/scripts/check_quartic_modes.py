"""Independent sampled check of the residue interpolation in (971)."""
from decimal import Decimal as D, localcontext
import json
from math import prod

PI = D('3.141592653589793238462643383279502884197169399375105820974944592307816406286')


def cosine(x):
    term = total = D(1)
    for k in range(1, 56):
        term *= -x*x / (2*k*(2*k-1))
        total += term
    return total


def orbit(t, radius):
    q = v = a = D(0)
    for j in range(-radius, radius+1):
        u = (t-j*PI).exp()
        s = 2/(u+1/u)
        h = (u-1/u)*s/2
        c = (-1 if j % 2 else 1)*s
        q += c
        v -= c*h
        a += c*(1-2*s*s)
    return tuple(D(2).sqrt()*x for x in (q, v, a))


def run(N, radius):
    table = [cosine(2*PI*(k if k <= N//2 else k-N)/N) for k in range(N)]
    states = [orbit(2*PI*j/N, radius) for j in range(N)]
    signal = [q**4+q*v+q*q+q for q,v,_ in states]
    ode = max(abs(a+q**3) for q,_,a in states)
    def mode(l, phase):
        # phase 0 for cosine, N/4 for negative sine
        raw = sum(f*table[(j*l+phase) % N] for j,f in enumerate(signal))/N
        u = (PI*l/2).exp()
        return (u-(-1)**l/u)*raw
    err = D(0)
    for phase in (0,N//4):
        for l in range(1,9):
            nodes = range(9+(l+1)%2,17,2)
            value = sum(mode(k,phase)*prod(D(l-j)/(k-j) for j in nodes if j!=k)
                        for k in nodes)
            err = max(err,abs(value-mode(l,phase)))
    assert ode < D('1e-26') and err < D('1e-18')
    return dict(samples=N,radius=radius,max_ode=format(ode,'.5E'),
                max_interpolation_component=format(err,'.5E'))


if __name__ == '__main__':
    with localcontext() as ctx:
        ctx.prec = 66
        print(json.dumps([run(128,24),run(256,40)],indent=2))
