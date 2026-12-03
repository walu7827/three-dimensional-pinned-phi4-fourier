"""R95. Finite-chain DC normalization and short records of the nonlinear 3D slab."""
import json
import numpy as np
from check_reverse import stiffness, draw


def dc(l, pi, f):
    assert abs(pi @ f) < 1e-12
    u = np.linalg.solve(-l + np.ones((len(f), 1))*pi, f)
    return float((pi*f) @ u)


def finite_chain(k):
    # Symmetric conductances at base speed. Last two states form the exterior.
    c = np.array([[0., 1., .4, .7, .1], [1., 0., .6, .1, .4],
                  [.4, .6, 0., .2, .8], [.7, .1, .2, 0., .5],
                  [.1, .4, .8, .5, 0.]])
    l = c - np.diag(c.sum(axis=1))
    speed = np.array([1., 1., 1., k, k])
    l *= speed[:, None]
    pi = 1/speed
    pi /= pi.sum()
    p = pi[:3].sum()
    q = np.linalg.solve(-l[3:, 3:], l[3:, :3])
    t = l[:3, :3] + l[:3, 3:] @ q
    f = np.array([1., -.25, -.75])
    j, jt = dc(l, pi, np.r_[f, 0., 0.]), dc(t, pi[:3]/p, f)
    reflected = l[:3, :3] + np.diag(l[:3, 3:].sum(axis=1))
    jr = dc(reflected, pi[:3]/p, f)
    assert np.max(abs(t.sum(axis=1))) < 1e-12 and abs(j-p*jt) < 1e-12
    assert abs(jr-jt) > .01
    return dict(exterior_speed=k, retained_mass=p, masked_physical_dc=j,
                trace_dc=jt, rejected_exit_dc=jr, error=abs(j-p*jt),
                return_law=q.tolist())


def stat(x):
    return [float(np.mean(x)), float(np.std(x, ddof=1)/np.sqrt(len(x)))]


def slab(n, m, r, seed, count=96):
    rng = np.random.default_rng(seed)
    k = stiffness(n, m)
    eps = n**-.5
    q, v, _, tries = draw(rng, count, np.linalg.cholesky(np.linalg.inv(k)), eps)
    q, v = q[::2], v[::2]
    face = np.r_[0:m*m, len(k)-m*m:len(k)]
    w = np.repeat([1., -1.], m*m)/(2*m)
    s = [dict(q=q.copy(), v=v.copy(), mask=[], heat=[]) for _ in range(2)]
    dt = 1/64
    c = np.exp(-dt)
    def step(state, h, noise):
        q, v = state['q'], state['v']
        state['mask'].append(np.max(np.abs(q), axis=1) < r)
        state['heat'].append(h*(v[:, face]**2 @ w))
        v -= h/2*(q@k + eps*q*q*q)
        q += h/2*v
        v[:, face] = np.exp(-h)*v[:, face] + np.sqrt(-np.expm1(-2*h))*noise
        q += h/2*v
        v -= h/2*(q@k + eps*q*q*q)
    for _ in range(16*32):
        z0, z1 = rng.normal(size=(2, count, len(face)))
        step(s[0], 2*dt, (c*z0+z1)/np.sqrt(1+c*c))
        step(s[1], dt, z0)
        step(s[1], dt, z1)
    out, data = [], []
    for state, h in zip(s, (2*dt, dt)):
        mask, heat = map(np.array, (state['mask'], state['heat']))
        b = 2.
        j = int(b/h)
        errs, phys, trace = [], [], []
        eligible = np.flatnonzero(mask[0])
        censored = 0
        for i in eligible:
            keep = heat[:, i][mask[:, i]]
            if len(keep) < j:
                censored += 1
                continue
            sj = mask[:j, i].sum()
            errs.append(abs(keep[:sj].sum()-(heat[:j, i]*mask[:j, i]).sum()))
            trace.append(keep[:j].sum())
            phys.append(heat[:j, i].sum())
        assert not censored and max(errs) < 1e-12 and len(eligible) >= 10
        assert np.sum(mask[:-1] & ~mask[1:]) > 0
        a = np.asarray(trace)**2/(2*b)-np.asarray(phys)**2/(2*b)
        data.append(a)
        out.append(dict(dt=h, observation=b, recorded_until=16, eligible=len(eligible),
                        censored=censored, fraction_outside=stat(1-mask.mean(axis=0)),
                        sampled_exits=int(np.sum(mask[:-1] & ~mask[1:])),
                        retained_heat_identity_max=float(max(errs)),
                        trace_minus_physical_with_conditioned_start=stat(a)))
    return dict(n=n, M=m, epsilon=eps, r=r, seed=seed, count=count, proposals=tries,
                estimates=out, paired_step_change=stat(data[1]-data[0]))


if __name__ == '__main__':
    print(json.dumps(dict(source='(A_L-A_R)/2; stats are mean and between-record SE',
                          chain=[finite_chain(k) for k in (.2, 1., 7.)],
                          slab=[slab(3, 3, 1.15, 9501), slab(4, 4, 1.25, 9507)]),
                     indent=2))
