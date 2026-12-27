"""Exact consistency checks for weak moment balances, independent of mixing.

Use a signed point evaluation and its left-right reflection as the response
functional, summed over the transverse symmetry group. Supply the resulting
nonzero weak residual on quadratics directly from L. This tests both the
quartic and finite-record terms. It does not model a stationary trajectory.
"""
import json
import numpy as np


def run(n, M, eps, seed):
    rng = np.random.default_rng(seed)
    D = M*M
    N = (n+1)*D
    ids = np.arange(N).reshape(n+1, M, M)
    perm = []
    for s in (1, -1):
        for t in (1, -1):
            for i in range(M):
                for j in range(M):
                    perm.append(np.roll(ids[:, ::s, ::t], (i, j), (1, 2)).ravel())
    perm = np.array(perm)
    rev = ids[::-1].ravel()
    q, p = rng.integers(-2, 3, size=(2,N), dtype=np.int64)
    eye = np.eye(N, dtype=np.int64)
    K = 7*eye
    for axis in (1, 2):
        for h in (-1, 1):
            K -= eye[np.roll(ids,h,axis).ravel()]
    for h in (-1, 1):
        K -= eye[ids[np.clip(np.arange(n+1)+h,0,n)].ravel()]
    g = np.zeros(N,dtype=np.int64)
    g[:D] = g[-D:] = 1
    T2 = np.diag(np.r_[np.ones(D,dtype=np.int64),
                        np.zeros(N-2*D,dtype=np.int64),-np.ones(D,dtype=np.int64)])
    def pair(a,b):
        ab = a[perm].T @ b[perm]
        return ab-ab[rev][:,rev]
    def eq(a,b):
        assert np.array_equal(a,b), np.max(abs(a-b))
    F = K @ q+eps*q**3
    Lp = -F-g*p
    # e[test] = sigma[test]+U[L test]. The diffusion constant drops since U[1]=0.
    eeq = pair(p,q)+pair(q,p)
    eep = T2+pair(Lp,p)+pair(p,Lp)
    Be = pair(Lp,q)+pair(p,p)
    P,Z,Y = pair(p,p),pair(p,q),pair(F,q)
    CZ = pair(p,q**3)+pair(q**3,p)
    CP = pair(F,q**3)-pair(q**3,F)
    EZ = K@eeq+eep
    EP = K@Be.T-Be@K
    eq(Z+Z.T,eeq)
    eq(Y,P-g[:,None]*Z-Be)
    eq(K@Z-Z@K,g[:,None]*P+P*g[None,:]-T2+eps*CZ+EZ)
    eq(K@P-P@K,-(g[:,None]*Z)@K+K@(Z.T*g[None,:])+eps*CP+EP)
    # Any common c works in the balance. Use 3c=2 to test all corrections.
    Khq = K@q+2*eps*q
    chi = q**3-2*q
    W = pair(Khq,chi)-pair(chi,Khq)
    eq(W,CP-2*(Y-Y.T))
    def block(H,i,j):
        i,j = max(0,min(i,n)),max(0,min(j,n))
        return H[i*D:(i+1)*D,j*D:(j+1)*D]
    def diff(H,m,j):
        return block(H,j+m,j-1)-block(H,j+m-1,j)
    count = 0
    for H in (P,Z):
        C = K@H-H@K
        for m in range(n+1):
            for j in range(n-m+1):
                eq(diff(H,m,j)-diff(H,m,j+1),block(C,j+m,j))
                count += 1
    full = eps*W+EP-2*eps*(Be-Be.T)
    for m in range(1,n):
        eq(2*diff(P,m,1),sum((block(full,j+m,j) for j in range(1,n-m)),
                              np.zeros((D,D),dtype=np.int64)))
        eq(diff(P,m,1),block(P,m,0)-block(P,m-1,0)
           -block(K@Z.T+eps*CP+EP,m,0))
    return dict(n=n,M=M,eps=eps,seed=seed,difference_blocks=count,
                full_sums=n-1,max_abs_quartic=int(abs(W).max()))


if __name__ == "__main__":
    print(json.dumps([run(n,3,eps,36000+10*n+eps)
          for n in (2,3,5,8,12) for eps in (0,1)],indent=2))
