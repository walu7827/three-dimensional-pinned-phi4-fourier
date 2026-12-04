"""R153. Joint transverse weights for one open Hartree birth.
Use single-thread BLAS. Reuse R152 boards and compare their stored marginals.
Deterministic quadrature, no stationary nonlinear data.
"""
import json
from pathlib import Path
import numpy as np
from check_face_grades import board


def measure(n, old):
    m = n
    N, D = n+1, m*m
    H, fixed, zero = board(n,m)
    labels = np.indices((m,m)).reshape(2,D).T
    def index(v):
        return (v[...,0] % m)*m + v[...,1] % m
    third = index(-labels[:,None]-labels[None,:])
    # Select a full graph q=R p that the sparse single-sum rule misses.
    # On odd m use 90-degree rotation. 2-to-1 sums on even m are still broad.
    rot = index(np.stack([-labels[:,1],labels[:,0]],axis=1))
    mass = 5 - 2*np.cos(2*np.pi*labels/m).sum(axis=1)
    equal = abs(mass[:,None]-mass[None,:]) < 1.e-12
    rows = np.arange(D)
    dims = [len(np.unique(x)) for x in (rows, rot, third[rows,rot])]
    out = []
    matrices = []
    for order in (48,96):
        nodes, weights = np.polynomial.legendre.leggauss(order)
        score = np.zeros((2,D,D))
        for x,w in zip(nodes,weights):
            t = n*(x+1)/2
            h = H(t).reshape(D,N*N)
            # Avoid storing the full (D,D,N,N) product.
            weight = (w*n*(1-t/n))/(D*D)
            for first in range(D):
                triple = h[first]*h*h[third[first]]
                score[0,first] += weight*triple.sum(axis=1)/N
                score[1,first] += weight*triple[:,(n//2)*(N+1)]
        assert score.min() > -1.e-14
        matrices.append(score)
        data = []
        for key,A in zip(('uniform','middle_site'),score):
            z = A.sum()
            B = A/z
            data.append(dict(input=key,total=float(z),rotation=float(B[rows,rot].sum()),
                             same_mass=float(B[equal].sum()),
                             largest_graph_per_row=float(B.max(axis=1).sum()),
                             largest_D_cells=float(np.sort(B.ravel())[-D:].sum()),
                             minimum=float(B.min())))
        ref = next(x for x in old['samples'] if x['order']==order)
        err = abs(score[0].sum()-ref['total'])
        marg = np.sort(score[0].sum(axis=1))[::-1].cumsum()/score[0].sum()
        err = max(err,*(abs(marg[int(k)-1]-v) for k,v in ref['largest_mass_share'].items()))
        assert err < 1.e-11
        out.append(dict(order=order,measurements=data,R152_max_error=float(err)))
    a,b = matrices
    discrepancy = np.sum(abs(a-b),axis=(1,2))/b.sum(axis=(1,2))
    return dict(n=n,M=m,D=D,rotation_support_sizes=dims,same_mass_fraction=float(equal.mean()),
                relative_L1_step_error=discrepancy.tolist(),samples=out)


if __name__ == '__main__':
    previous = json.loads(Path(__file__).with_name('round152_face_grades.json').read_text())
    print(json.dumps(dict(model='open Hartree position triple, mother zero, eps=n^(-1/2)',
                          normalization='2 int_0^n (1-t/n) dt, two free transverse labels, D^(-2)',
                          boards=[measure(r['n'],r) for r in previous['boards']]),indent=2))
