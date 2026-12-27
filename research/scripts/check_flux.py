"""Small Gibbs matrices. Test cut identities, reverse heat and two different sources."""
import json
import numpy as np
from check_crossing_tail import exponential
from check_return_flux import slab_matrices
from grade_hermite import assemble

norm, solve = np.linalg.norm, np.linalg.solve


def sample(N, top, eps, order):
    T, src, th, _, grade = slab_matrices(N, top, order, eps, assemble=assemble)
    K, B = (N-1)*T, np.sqrt(N-1)*src
    eye = np.eye(len(B))
    u = solve(K, B)
    G = .5-B@u
    eta = .04
    errors = [norm(K.T-th[:, None]*K*th[None, :])]
    # Two different compressions give different g. Keep that exact finite term.
    # The small common quadratic perturbation ensures nonzero weak defects.
    trials = []
    directions = []
    A = K[:, (grade>=4) & (grade<=top-2)]
    normal = A.T@A+np.eye(A.shape[1])
    for j in (2, top-2):
        mask = grade<=j
        p = np.zeros_like(B)
        p[mask] = solve(K[np.ix_(mask, mask)], B[mask])
        b = np.where(grade==j+2, B-K@p, 0.)
        p += eta**2*B
        r = K@p-B+b
        graph = {}
        for cut in range(2, top+1, 2):
            target = np.where(grade<=cut, r, 0.)
            q = np.zeros_like(B)
            q[(grade>=4) & (grade<=top-2)] = solve(normal, A.T@target)
            e = target-K@q
            errors.extend([norm(A.T@e-q[(grade>=4) & (grade<=top-2)]), abs(B@q)])
            graph[cut] = e, q
            if cut<=j or cut==top:
                directions.extend([e, th*e])
        e, q = graph[top]
        a, bh = p-q, b-e
        errors.append(norm(K@a-B+bh))
        trials.append((p, b, r, graph, a, bh, .5-B@p))
    assert abs(trials[0][1]@trials[1][1])<1.e-14
    U, sv, _ = np.linalg.svd(np.stack(directions, axis=1), full_matrices=False)
    U = U[:, sv>1.e-10*sv[0]]
    D = eta*U@U.T
    f, y = solve(K+D, B), solve(K.T+D, B)
    GD = .5-B@f
    z = D@f
    v, back = solve(K, z), solve(K.T, z)
    m, t = z@v, z@f
    assert min(m,t)>0.
    corr = (B@v)*(B@back)/(m+t)
    errors.extend([abs(m-z@back), abs(t-z@z/eta), abs(m+t-B@back),
                   abs(G-GD+corr), norm(u-v-f)])
    omitted = []
    for p, b, r, graph, a, bh, g in trials:
        for j in range(2, top, 2):
            P = grade<=j
            lo, hi = grade==j, grade==j+2
            C = -K[np.ix_(hi,lo)]
            first, second = y[hi]@C@p[lo], p[hi]@C@y[lo]
            e, q = graph[j]
            rhs = g-GD-y@(P*b)+y@e-(D@y)@q+(D@y)@(P*p)
            errors.append(abs(first+second-rhs))
            omitted.append(abs(first-rhs))
            # Polarized high-order power. D does not enter the original u.
            pt, ut = (~P)*p, (~P)*u
            power = pt@(K+K.T)@ut
            errors.append(abs(power-u[hi]@C@p[lo]-p[hi]@C@u[lo]-(r-b)@ut))
    rows = []
    for i,l in [(0,1),(1,0)]:
        _, bi, _, gi, ai, hi, _ = trials[i]
        _, bl, _, gl, al, hl, g = trials[l]
        signed = (th*hi)@solve(K, hl)
        errors.append(abs(G-g+signed+(th*ai)@hl))
        Rb = solve(K+D, bl)
        ei, el = gi[top][0], gl[top][0]
        errors.extend([norm(Rb-f+al-solve(K+D,D@al+el)),
                       abs((th*bi)@Rb-y@bl+(th*ai)@(bl-D@Rb)-(th*ei)@Rb)])
        for s in (.5, 9., 80.):
            avg = solve(K, eye-exponential(-s*K))/s
            R = solve(K, eye-avg)
            V = .5-B@R@B
            pred = g-(th*hi)@R@hl+B@avg@al-(th*ai)@(eye-avg)@hl
            errors.append(abs(V-pred))
        rows.append(dict(source_orders=[(2,top-2)[j]+2 for j in (i,l)],
                         g=float(g), signed=float(signed),
                         missed_without_parity=float(abs(signed-hi@solve(K,hl))),
                         missed_without_corrections=float(abs(signed-(th*bi)@solve(K,bl)))))
    assert max(errors)<1.e-8 and max(omitted)>1.e-7 and abs(corr)>1.e-7
    return dict(N=N,top=top,eps=eps,order=order,eta=eta,rank=U.shape[1],
                G=float(G),GD=float(GD),correction=float(corr),
                missed_without_second_edge=float(max(omitted)),
                max_error=float(max(errors)),pairs=rows)


if __name__ == '__main__':
    results = [sample(N,d,eps,o) for N,d,eps in [(2,8,.2),(3,6,.12)] for o in (96,128)]
    for a,b in zip(results[::2],results[1::2]):
        assert a['rank']==b['rank']
        assert max(abs(a[k]-b[k]) for k in ('G','GD','correction'))<1.e-9
    print(json.dumps(results,indent=2))
