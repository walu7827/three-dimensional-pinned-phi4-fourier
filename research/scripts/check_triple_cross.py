"""R86. Finite matrix checks only. All quadratures are deterministic."""
import json
import numpy as np
from check_return_trace import slab, expm


def cube(rows):
    return np.einsum('...a,...b,...c->...abc', rows, rows, rows).reshape(
        rows.shape[:-1]+(-1,))


def physical(gen):
    # Reconstruct the whole real generator from the transverse Fourier blocks.
    n = len(gen)
    h = np.fft.ifft2(gen, axes=(0, 1))
    assert abs(h.imag).max() < 1e-13
    return np.block([[h[(x-u) % n, (y-v) % n].real
                      for u,v in np.ndindex(n,n)] for x,y in np.ndindex(n,n)])


def crosses(gen, nodes):
    n = len(gen)
    x,w = np.polynomial.legendre.leggauss(nodes)
    t,w = (1+x)*n/2, w*n/2
    g = physical(gen)
    k = np.arange(len(g)).reshape(-1, 2*(n+1))[:, :n+1].ravel()
    u = expm(t[:,None,None]*g)
    theta = np.tile(np.repeat([1., -1.], n+1), n*n)
    assert np.max(abs(theta[:,None]*u*theta-u.swapaxes(-1,-2))) < 1e-12
    # Shared slots. First form each three-leg time integral independently.
    def read(mats):
        return sum(c*cube(m[k]) for c,m in zip(w,mats))/np.sqrt(n)
    plus, minus = read(u), read(u.swapaxes(-1,-2))
    opposite = plus @ minus.T
    same = plus @ plus.T
    # Compare to entrywise cubes of the two-time one-particle kernels.
    grid = (t[:,None]+t).ravel()
    weights = np.outer(w,w).ravel()/n
    summed = expm(grid[:,None,None]*g)[:, k][:,:,k]
    direct = np.einsum('t,tij->ij', weights, summed**3)
    error = np.max(abs(direct-opposite))
    assert error < 5e-12
    # Same orientation has U(t)U(u)* with friction, not a time difference group.
    diff = sum(a*b*((p[k] @ q[k].T)**3) for p,a in zip(u,w)
               for q,b in zip(u,w))/n
    assert np.max(abs(diff-same)) < 5e-12
    assert np.linalg.norm(opposite-same) > .01

    # Disjoint ordered triples, all transverse momenta zero. Strip the two
    # constant transverse factors. Fix both normal layer labels at the middle.
    m = n//2
    h = gen[0,0]
    z = expm(grid[:,None,None]*h)
    left, right = cube(z[:,:,m]), cube(z[:,m,:])
    mat = left.T @ (weights[:,None]*right)
    # Check selected columns/rows directly, propagating each slot on each side.
    idx = np.array([[0,1,2],[1,1,1],[4,2,1],[3,0,4]])
    ix = np.ravel_multi_index(idx.T,(len(h),)*3)
    sub = np.zeros((len(ix),len(ix)))
    v = expm(t[:,None,None]*h)
    for a,p in zip(w,v):
        for b,q in zip(w,v):
            out = (p[idx,:] @ q[:,m]).prod(1)
            inp = (q.T[idx,:] @ p[m,:]).prod(1)
            sub += (a*b/n)*np.outer(out,inp)
    assert np.max(abs(mat[np.ix_(ix,ix)]-sub)) < 1e-12
    s = np.linalg.svd(mat,compute_uv=False)
    rank = int(np.count_nonzero(s > 1e-8*s[0]))
    upper = weights @ (np.linalg.norm(left,axis=1)*np.linalg.norm(right,axis=1))
    assert rank > 1 and s.sum() <= upper+1e-12
    assert np.sum(mat**2) <= s[0]*s.sum()+1e-12
    return dict(nodes=nodes, shared_sum_error_below_5e_12=bool(error < 5e-12),
                shared_opposite_op=float(np.linalg.norm(opposite,2)),
                shared_same_op=float(np.linalg.norm(same,2)),
                disjoint_rank_rel_1e_8=rank, disjoint_op=float(s[0]),
                disjoint_hs_sq=float(s@s), disjoint_nuclear=float(s.sum()),
                disjoint_nuclear_triangle=float(upper))


def edge(n):
    # Unit bulk frequencies, no Hartree shift. One ++ row at the exact corner.
    # Two odd extensions, one unitary doubled-grid Fourier transform and
    # one physical-position factor 1/(sqrt(2)*omega) on each leg.
    assert n % 2 == 0
    a = np.cos(np.pi*np.arange(1,n)/n)
    b = np.cos(2*np.pi*np.arange(n)/n)
    h = a[:,None,None]+b[:,None]+b
    p,q = np.sqrt(7-2*h), np.sqrt(7+2*h)
    keep = abs(p+q-2*np.sqrt(7)) <= 1/n
    v = 2*n**3
    row = -1/(np.sqrt(v)*p*q)
    if n == 4:
        # Independent site-level contraction, including all off-pair entries.
        j,k,l = np.indices((2*n,n,n)).reshape(3,-1)
        r,s,t = np.indices(p.shape).reshape(3,-1)
        modes = (np.sqrt(2/n)*np.sin(np.pi*np.outer(j,r+1)/n)
                 *np.exp(2j*np.pi*(np.outer(k,s)+np.outer(l,t))/n)/n
                 /(np.sqrt(2)*p.ravel()))
        direct = modes.T @ (((-1.)**(j+k+l))[:,None]*modes)/np.sqrt(v)
        ids = np.ravel_multi_index((n-2-r,(n//2-s)%n,(n//2-t)%n),p.shape)
        exact = np.zeros_like(direct)
        exact[np.arange(len(ids)),ids] = row.ravel()
        assert np.max(abs(direct-exact)) < 1e-13
    return dict(n=n, count=int(keep.sum()), total=int(p.size),
                scaled_fraction=float(np.sqrt(n)*keep.mean()),
                scaled_op=float(np.sqrt(v)*abs(row[keep]).max()),
                scaled_hs=float(n**.25*np.linalg.norm(row[keep])))


def rounded(x):
    if isinstance(x,dict):
        return {k:rounded(v) for k,v in x.items()}
    if isinstance(x,list):
        return [rounded(v) for v in x]
    return round(x,10) if isinstance(x,float) else x


if __name__ == "__main__":
    g = slab(2)
    out = dict(model="Auxiliary Hartree n=M=2, n eps^2=1, unit constants",
               times="Gauss-Legendre on [0,n]^2, h=h'=0, factor 1/n",
               crosses=[crosses(g,k) for k in (10,20,32)],
               edge_model="Bulk D0=7, M=n, ++ only, width 1/n, V'=2n^3",
               corner=[edge(n) for n in (4,16,32,64,128)])
    for key in ('shared_opposite_op','shared_same_op','disjoint_op','disjoint_hs_sq'):
        assert abs(out['crosses'][-1][key]-out['crosses'][-2][key]) < 1e-9
    print(json.dumps(rounded(out),indent=2))
