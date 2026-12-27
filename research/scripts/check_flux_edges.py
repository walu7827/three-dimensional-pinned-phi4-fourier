"""Finite Gibbs Galerkin checks of the two-edge identities. No DC extrapolation."""
import json
import numpy as np
from check_return_flux import slab_matrices
from check_crossing_tail import exponential
from grade_hermite import assemble


def run(layers, top, order):
    T, b, theta, _, grades = slab_matrices(layers, top, order, assemble=assemble)
    K, B = (layers-1)*T, np.sqrt(layers-1)*b
    H = theta[:, None]*K
    ev, Q = np.linalg.eigh(H)
    N = len(B)
    eye = np.eye(N)
    u = np.linalg.solve(K, B)
    # Auxiliary damped polynomial, then a minimum graph norm correction.
    J = top-2
    p = np.zeros(N)
    lo = grades <= J
    p[lo] = np.linalg.solve((K+.07*eye)[np.ix_(lo,lo)], B[lo])
    A = K[lo, :]
    R = np.linalg.cholesky(eye+K.T@K)
    Z = np.linalg.solve(R, A.T).T
    q = np.linalg.lstsq(Z, (B-K@p)[lo], rcond=1.e-13)[0]
    v = p+np.linalg.solve(R.T, q)
    gap = B@(v-u)
    errors = [np.max(abs(H-H.T)), np.linalg.norm((B-K@v)[lo])]
    cuts = np.arange(2, J+1, 2)
    V = np.stack([v*(grades <= l) for l in cuts], axis=1)
    z = B[:, None]-K@V
    for l, src in zip(cuts, z.T):
        errors.append(np.linalg.norm(src[(grades != l) & (grades != l+2)]))
    ret = (theta[:, None]*z).T@np.linalg.solve(K,z)
    errors.append(np.max(abs(ret+gap+np.diag(np.sum(theta[:,None]*z*V,axis=0)))))
    # Lose the low residual before imposing the equations. Keep only the edge.
    wrong = np.stack([(B-K@(p*(grades <= l)))*np.isin(grades,[l,l+2])
                      for l in cuts], axis=1)
    fake = (theta[:,None]*wrong).T@np.linalg.solve(K,wrong)
    dropped = np.max(abs(np.triu(fake+B@(p-u),1)))
    # One-sided smoothing of the upper edge. All lower rows stay untouched.
    l = int(cuts[-1])
    S = K[:,grades > l]
    t = -K@(v*(grades == l))*(grades == l+2)
    q = np.linalg.solve(np.eye(S.shape[1])+S.T@S, S.T@t)
    vv = V[:,-1].copy()
    vv[grades > l] += q
    zz = B-K@vv
    errors += [np.linalg.norm(zz[grades<l]),abs((theta*zz)@np.linalg.solve(K,z[:,0])+gap)]
    # Spectral product at each eigenvalue. Repeated eigenvalues need no alignment.
    a, c, f = Q.T@B, Q.T@(theta*z[:,0]), Q.T@(theta*z[:,-1])
    vi, vm = Q.T@V[:,0], Q.T@V[:,-1]
    errors.append(np.max(abs((c*f-a*a)/ev+a*(vi+vm)-ev*vi*vm)))
    errors.append(abs(np.sum(c*f/ev)+gap))
    # The fixed 0.5 window can be empty on small plates. Also take a
    # nonempty symmetric interval and bound TV without dividing small errors.
    fixed = abs(ev) < .5
    radius = float(np.sort(abs(ev))[N//5])
    band = abs(ev) <= radius*(1+1.e-12)
    tv = np.sum(abs((c*f-a*a)[band]/ev[band]))
    bound = (np.linalg.norm(a[band])*(np.linalg.norm(V[:,0])+np.linalg.norm(V[:,-1]))
             +radius*(1+1.e-12)*np.linalg.norm(V[:,0])*np.linalg.norm(V[:,-1]))
    assert 0 < tv <= bound+1.e-10
    # Compare the hard spectral cut to the original positive resolvent.
    excess = []
    for width in (.5, radius, 2*radius):
        keep = abs(ev) > width
        fq = Q[:,keep]@(a[keep]/ev[keep])
        uq = np.linalg.solve(K+width*eye, B)
        Dq = a[~keep]@a[~keep]/width+width*(fq@fq)
        diff = fq-uq
        excess.extend([Dq-4*width*(uq@uq), 4*width*(uq@uq)-.5,
                       abs(B@diff)-np.sqrt(2)*Dq, diff@K@diff-Dq/2])
    assert max(excess) < 1.e-10
    # Check rank-two regularization and the real power inequality.
    D = 100*(np.outer(zz,zz)+np.outer(theta*zz,theta*zz))
    du = np.linalg.solve(K+D,B)-vv
    power = du@(K+D)@du
    cap = (.1+np.sqrt(max(0.,vv@D@vv)))**2
    assert -1e-10 <= power <= cap+1.e-10
    # Integrate twice using a single exponential of a block matrix.
    r = 2.3
    # A short Taylor step followed by doubling.
    # [P, integral P, double integral P] from one triangular exponential.
    zero = np.zeros_like(K)
    block = np.block([[-K,eye,zero],[zero,zero,eye],[zero,zero,zero]])
    mat = exponential(block*r)
    P, avg, tri = mat[:N,:N], mat[:N,N:2*N]/r, mat[:N,2*N:]/r
    i,m = V[:,0],theta*V[:,-1]
    val = (theta*z[:,-1])@tri@z[:,0]
    rhs = B@tri@B-B@(eye-avg)@i-m@(eye-avg)@B+m@K@i-m@(eye-P)@i/r
    errors.append(abs(val-rhs))
    assert max(errors) < 2.e-9
    return dict(layers=layers, top=top, order=order, dimension=N,
                gap=float(gap), off_diagonal=float(ret[-1,0]),
                omitted_low_error=float(dropped), fixed_count=int(sum(fixed)),
                radius=radius, count=int(sum(band)), spectral_tv=float(tv),
                max_cut_excess=float(max(excess)),
                tv_bound=float(bound), power=float(power), cap=float(cap),
                triangle=float(val), max_identity_error=float(max(errors)))


if __name__ == '__main__':
    cases = [run(l,t,q) for l,t in [(2,10),(3,8)] for q in (96,128)]
    fields = ['gap','off_diagonal','omitted_low_error','spectral_tv','triangle','power','cap']
    change = max(abs(a[k]-b[k]) for a,b in zip(cases[::2],cases[1::2]) for k in fields)
    assert change < 2.e-8
    print(json.dumps(dict(cases=cases, max_change=change), indent=2))
