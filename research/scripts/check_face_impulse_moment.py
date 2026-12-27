"""Fixed-board harmonic two-bath first moments. All times are physical."""
import json
import numpy as np


def case(n, mass, t_over_n):
    N = n + 1
    K = mass * np.eye(N)
    D = np.diff(np.eye(N), axis=0)
    K += D.T @ D
    ev, U = np.linalg.eigh(K)
    root = (U * np.sqrt(ev)) @ U.T
    B = np.eye(2*N)[:, [N, 2*N-1]]
    A = np.block([[0*root, root], [-root, 0*root]]) - B @ B.T
    eig, V = np.linalg.eig(A)
    assert np.max(eig.real) < 0
    X, Y = B.T @ V, np.linalg.solve(V, B)
    f = eig[:, None] + eig[None, :]
    cross, first = {}, np.zeros((2, 2))
    for a in range(2):
        for b in range(2):
            c = X[a] * Y[:, b]
            w = c[:, None] * c[None, :]
            first[a, b] = np.sum(w / f**2).real
            if (a, b) == (0, 1):
                for u in t_over_n:
                    t = n*u
                    # Direct difference of infinite and triangular integrals.
                    dc = -2*np.sum(w/f).real
                    early = 2*np.sum(w*(np.expm1(t*f)-t*f)/(t*f**2)).real
                    late = dc-early
                    independent = -2*np.sum(w*np.expm1(t*f)/(t*f**2)).real
                    assert abs(independent-late) < 2e-10
                    assert -2e-11 <= late <= 2*first[a,b]/t + 2e-10
                    cross[u] = dict(dc=dc, triangular=early, late=late,
                                    first_moment_bound=2*first[a,b]/t)
    err = abs(first.sum()-2*N/4)
    assert err < 1e-8 and np.allclose(first, first[::-1, ::-1])
    return dict(n=n, mass=mass, moment_matrix=first.tolist(),
                trace_sum_error=err, cross=cross)


if __name__ == '__main__':
    print(json.dumps([case(n, m, [2, 8, 32]) for n in [3, 7, 13]
                      for m in [1, 3, 6, 9]], indent=2))
