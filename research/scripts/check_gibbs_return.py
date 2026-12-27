"""Independent Gibbs quadrature for the polynomial correction (408).

Use a single transverse site and the actual free path. Evaluate mixed moments
directly by transfer along the path, without integration by parts for the test.
"""
import json
from functools import lru_cache
import numpy as np


def check(N, eps, order):
    z, w = np.polynomial.hermite.hermgauss(order)
    x = z*np.sqrt(2)
    w *= np.exp(-eps*x**4/4)
    transfer = np.exp(-0.5*(x[:, None]-x[None, :])**2)
    mono = [w*x**k for k in range(7)]

    @lru_cache(None)
    def integral(indices):
        v = mono[indices.count(0)]
        for i in range(1, N):
            v = (v @ transfer)*mono[indices.count(i)]
        return float(v.sum())

    def moment(*idx):
        return integral(tuple(sorted(idx)))/integral(())

    I = np.eye(N)
    dx = np.diff(I, axis=0)
    K = I+dx.T @ dx
    Sigma = np.array([[moment(i,j) for j in range(N)] for i in range(N)])
    H = np.linalg.inv(Sigma)
    c = 0.
    for _ in range(100):
        c = ((3+3*eps*c)**2-4)**(-0.5)
    C = (H-K)/eps-3*c*I
    # Same finite Neumann coefficients as (400), here a=3.
    m = int(np.sqrt(np.log(N+1)))
    Lc = 5*I-2*(np.eye(N,k=1)+np.eye(N,k=-1))
    term = I[:,0]/9
    beta = term.copy()
    for _ in range(m):
        term = term-Lc @ term/9
        beta += term
    S = sum(beta[j-1]*(np.eye(N,k=-j)-np.eye(N,k=j)) for j in range(1,N))
    B = H @ S @ C-C @ S @ H
    lam, V = np.linalg.eigh(H)
    J0 = V.T @ B @ V
    gap = lam[:,None]-lam[None,:]
    J = V @ np.divide(J0,gap,out=np.zeros_like(gap),where=gap!=0) @ V.T
    J = (J-J.T)/2
    M = S @ (K+3*eps*c*I)+eps*J
    # Original B_ext = -F' S K_h q / eps. Corrected = -F' M q / eps.
    # Expand actual F and integrate polynomials up to degree six directly.
    def raw(T):
        T2 = K @ T
        def value(*extra):
            return -sum(T2[i,j]*moment(i,j,*extra)/eps+
                        T[i,j]*moment(i,i,i,j,*extra)
                        for i in range(N) for j in range(N))
        return max([abs(value())]+[abs(value(i,j)) for i in range(N) for j in range(i+1)])
    before = raw(S @ (K+3*eps*c*I))
    after = raw(M)
    # Independent identity for the face momentum rows including endpoint signs.
    row = dx.copy()
    dstar = -row.T @ beta[:N-1]
    face = np.outer(I[0],dstar)-np.outer(I[-1],dstar[::-1])
    face_err = np.max(abs((M+M.T)-(face+face.T)))
    comm_err = np.max(abs(H @ J-J @ H-B))
    assert face_err < 1e-12
    if order >= 96:
        assert before > 1e-4 and after < 1e-9 and comm_err < 1e-11
    return dict(N=N,epsilon=eps,order=order,max_raw_pair_before=before,
                max_raw_pair_after=after,commutator_error=float(comm_err),
                face_error=float(face_err))


if __name__ == "__main__":
    print(json.dumps([check(n,0.15,k) for n in (4,7,10) for k in (24,48,96)],indent=2))
