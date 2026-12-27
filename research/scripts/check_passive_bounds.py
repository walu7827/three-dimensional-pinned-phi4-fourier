"""Parity endpoints against independent finite Gibbs closures. Needs NumPy."""
import json
import numpy as np
from check_return_flux import slab_matrices
from grade_hermite import assemble


def case(layers, top, order):
    T, b, theta, _, grades = slab_matrices(layers, top, order, assemble=assemble)
    K = (layers-1)*T
    B = np.sqrt(layers-1)*b
    rows, errors = [], []
    for s in (0., .035):
        A = K+s*np.eye(len(K))
        u = np.linalg.solve(A, B)
        reference = .5-B@u
        last = None
        for j in range(2, top+1, 2):
            m = sum(grades <= j)
            L, g = A[:m, :m], B[:m]
            edge = grades[:m] == j

            def power(x):
                return float(x@L@x)

            def projected(mask):
                x = np.zeros(m)
                block = L[np.ix_(mask, mask)]
                x[mask], _, rank, _ = np.linalg.lstsq(block, g[mask], rcond=1.e-12)
                errors.append(float(np.linalg.norm((g-L@x)[mask])))
                return x, int(sum(mask)-rank)

            a, na = projected(~edge | (theta[:m] == 1))
            b0, nb = projected(~edge | (theta[:m] == -1))
            hard, nh = projected(np.ones(m, dtype=bool))
            lower, upper = .5-g@a, .5-g@b0
            width = upper-lower
            if not s:
                # (927) in all assembled rows, including the next raising row
                # whenever j is below the finite reference cutoff.
                sign = theta[:m]
                f = .5*(a-sign*a+b0+sign*b0)
                F = np.pad(f, (0, len(B)-m))
                delta = np.pad(sign*(b0-a), (0, len(B)-m))
                sym = (K+K.T)/2
                errors.extend([np.linalg.norm(f[edge]),
                               np.linalg.norm(K@F-B-sym@delta),
                               abs(delta@sym@delta-width)])
                if j >= 4:
                    k = sum(grades == 2)
                    p = np.zeros_like(B)
                    p[:k] = np.linalg.solve(K[:k, :k], B[:k])
                    w = K@p-B
                    g0 = .5-B@p
                    errors.extend([abs(lower-g0-(sign*a)@w[:m]),
                                   abs(upper-g0-(sign*b0)@w[:m])])
            # Deliberately non-symmetric and rank deficient on the last grade.
            t = np.flatnonzero(edge)[:2]
            mod = L.copy()
            mod[np.ix_(t,t)] += np.array([[.7, 1.], [-1., 0.]])
            changed = np.linalg.lstsq(mod, g, rcond=1.e-12)[0]
            errors.append(float(np.linalg.norm(mod@changed-g)))
            tail = float(u[m:]@A[m:, m:]@u[m:])
            for x, loss in [(u[:m], tail), (hard, 0.), (changed, .7*changed[t[0]]**2)]:
                value = .5-g@x
                errors.extend([abs(value-lower-loss-power(x-a)),
                               abs(upper-value-loss-power(x-b0)),
                               abs(width/4-loss-power(x-(a+b0)/2))])
            errors.append(abs(width-power(a-b0)))
            if last is not None:
                aa = np.pad(last[0], (0, m-len(last[0])))
                bb = np.pad(last[1], (0, m-len(last[1])))
                errors.extend([abs(lower-last[2]-power(aa-a)),
                               abs(last[3]-upper-power(bb-b0)),
                               max(0., last[2]-lower, upper-last[3])])
            last = a, b0, lower, upper
            rows.append(dict(s=s, j=j, lower=lower, upper=upper, width=width,
                             true_in_reference=reference, tail=tail,
                             hard=.5-g@hard, changed=.5-g@changed,
                             nullities=[na, nb, nh]))
    assert max(errors) < 2.e-9, max(errors)
    return dict(layers=layers, M=1, eps=.2, top=top, order=order,
                max_error=max(errors), rows=rows)


if __name__ == '__main__':
    cases = [case(n, top, order) for n, top in [(2, 10), (3, 8)] for order in (96, 128)]
    changes = []
    for c, d in zip(cases[::2], cases[1::2], strict=True):
        for x, y in zip(c['rows'], d['rows'], strict=True):
            assert x['nullities'] == y['nullities']
            changes.extend(abs(x[k]-y[k]) for k in x if k != 'nullities')
    assert max(changes) < 2.e-9
    print(json.dumps(dict(max_change=max(changes), cases=cases), indent=2))
