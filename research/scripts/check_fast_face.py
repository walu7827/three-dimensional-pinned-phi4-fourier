"""Short-time nonlinear paired-path test. No stationarity is assumed at launch."""
import json
import numpy as np

N, M, count = 7, 4, 12
depths = np.arange(1, 4)
amps = np.array([8., 16., 32., 64., 48., 96.])
d = .4
end = 2.5
steps = 512
seed = 301742


def force(q):
    f = -q - q*q*q
    for ax in (-1, -2):
        f += np.roll(q, 1, ax) + np.roll(q, -1, ax) - 2*q
    diff = q[..., 1:, :, :] - q[..., :-1, :, :]
    f[..., :-1, :, :] += diff
    f[..., 1:, :, :] -= diff
    return f


def limit():
    # Q'=P, P'=-Q^3 and the first five successive zero-initial primitives.
    def rhs(x):
        return np.r_[x[1], -x[0]**3, x[0], x[2:-1]]
    x = np.r_[1., np.zeros(6)]
    out = [x[[2, 4, 6]]]
    h = end/(steps*4)
    for i in range(steps*4):
        a = rhs(x)
        b = rhs(x+h*a/2)
        c = rhs(x+h*b/2)
        e = rhs(x+h*c)
        x += h*(a+2*b+2*c+e)/6
        if (i+1) % 4 == 0:
            out.append(x[[2, 4, 6]])
    return np.asarray(out)


def launch(rng):
    shape = (3, count, N, M, M)
    q = np.repeat((.3*rng.normal(size=shape))[:, None], 2, axis=1)
    p = np.repeat(rng.normal(size=shape)[:, None], 2, axis=1)
    noise = rng.normal(size=(steps, 3, 1, count, 2, M, M))
    return q, p, noise


def solve(q, p, noise, amp, stride):
    q, p = q.copy(), p.copy()
    for j, r in enumerate(depths):
        q[j, 0, :, r, 0, 0] = amp
        q[j, 1, :, r, 0, 0] = 0
        p[j, :, :, r, 0, 0] = 0
    h = end/(steps*amp)
    if stride == 2:
        c = np.exp(-h)
        noise = (c*noise[::2]+noise[1::2])/np.sqrt(1+c*c)
    h *= stride
    c = np.exp(-h)
    scale = np.sqrt(-np.expm1(-2*h)*np.array([1+d/2, 1-d/2]))[:, None, None]
    out = [np.zeros((3, count))]
    F = force(q)
    for z in noise:
        p += .5*h*F
        q += .5*h*p
        p[..., ::N-1, :, :] = c*p[..., ::N-1, :, :] + scale*z
        q += .5*h*p
        F = force(q)
        p += .5*h*F
        out.append(p[:, 0, :, 0, 0, 0]-p[:, 1, :, 0, 0, 0])
    return np.array(out)


def rms(x):
    y = x*x
    return np.sqrt((y[1:-1].sum(axis=0)+.5*(y[0]+y[-1]))/(len(y)-1))


if __name__ == '__main__':
    ref = limit()[:, :, None]
    norm = rms(ref)
    rows = []
    for i, ss in enumerate(np.random.SeedSequence(seed).spawn(len(amps))):
        amp = amps[i]
        args = launch(np.random.default_rng(ss))
        fine = solve(*args, amp, 1)
        coarse = solve(*args, amp, 2)
        scaled = fine*amp**(2*depths[:, None]-2)
        err = rms(scaled-ref)/norm
        dt = rms(fine[::2]-coarse)/rms(fine[::2])
        raw = rms(fine)
        for j, r in enumerate(depths.tolist()):
            rows.append(dict(amplitude=amp,held_out=i>=4,depth=r,
                             face_rms=float(raw[j].mean()),
                             limit_rms=float(norm[j,0]),
                             mean_relative_error=float(err[j].mean()),
                             standard_error=float(err[j].std(ddof=1)/np.sqrt(count)),
                             max_step_difference=float(dt[j].max()),
                             path_rms=raw[j].tolist(),path_errors=err[j].tolist(),
                             path_step_differences=dt[j].tolist()))
    print(json.dumps(dict(n=N-1,M=M,epsilon=1.,g=1.,pinning=1.,delta=d,paths=count,
                          scaled_end=end,steps=steps,seed=seed,numpy=np.__version__,
                          rows=rows),indent=2,allow_nan=False))
