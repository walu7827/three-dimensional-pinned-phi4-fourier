"""Check the static elimination, source and parity signs on finite Gibbs matrices."""
import json
import numpy as np
from check_zero_width import gibbs_matrix


def source(K, H, eps):
    # (408), (421), (422), one transverse point, same Neumann truncation as (400).
    N = len(K)
    eye = np.eye(N)
    c = 0.
    for _ in range(100):
        c = ((3+3*eps*c)**2-4)**(-0.5)
    Kh = K+3*eps*c*eye
    Lc = 5*eye-2*(np.eye(N,k=1)+np.eye(N,k=-1))
    term = eye[:,0]/9
    beta = term.copy()
    for _ in range(int(np.sqrt(np.log(N+1)))):
        term = term-Lc @ term/9
        beta += term
    S = sum(beta[j-1]*(np.eye(N,k=-j)-np.eye(N,k=j)) for j in range(1,N))
    C = (H-Kh)/eps
    B = H @ S @ C-C @ S @ H
    lam, V = np.linalg.eigh(H)
    gap = lam[:,None]-lam[None,:]
    J = V @ np.divide(V.T @ B @ V,gap,out=np.zeros_like(gap),where=gap!=0) @ V.T
    M = S @ Kh+eps*(J-J.T)/2
    KM = K @ M
    return [pair for i in range(N) for j in range(N)
            for pair in ((-KM[i,j]/2,(i,j)),(-eps*M[i,j]/2,(i,i,i,j)))]


def fast(stiff, basis, chol, threshold):
    # Matrix on highest monomials in the mirror-odd basis. Columns are images.
    N = len(stiff)
    idx = {term[0][1]: i for i,term in enumerate(basis)}
    rot = np.zeros((len(idx),len(idx)))
    for i,term in enumerate(basis):
        for sign,a in term:
            for t,v in enumerate(a):
                rest = a[:t]+a[t+1:]
                rows = [(v+N,-1.)] if v<N else enumerate(stiff[v-N])
                for j,w in rows:
                    b = tuple(sorted(rest+(j,)))
                    if b in idx:
                        rot[idx[b],i] += sign*w
    # Cholesky orthogonalization is degree ordered. Diagonal blocks map
    # highest coefficients to the coordinates on the true orthogonal grade.
    eig,V = np.linalg.eig(rot)
    assert abs(eig.real).max() < 1e-8
    keep = eig.imag > threshold
    X = chol.T @ np.column_stack((V[:,keep].real,V[:,keep].imag))
    assert np.linalg.matrix_rank(X) == X.shape[1]
    return np.linalg.qr(X)[0]


def check(N, order):
    eps = 0.2
    K,H,_,basis,k,gram,T,_,mat = gibbs_matrix(order,N,eps)
    chol = np.linalg.cholesky(gram)
    U = np.linalg.inv(chol)
    T = U @ T @ U.T
    Y = (U @ mat(basis,[source(K,H,eps)]))[:,0]
    leak = np.linalg.norm(Y[:k])
    Y[:k] = 0.  # remove only measured quadrature leakage
    par = np.array([(-1)**sum(i>=N for i in b[0][1]) for b in basis])
    assert np.linalg.norm(par[:,None]*T*par-T.T) < 1e-6
    p2 = fast(H,basis[:k],chol[:k,:k],N**(-2/3))
    p4 = fast(K,basis[k:],chol[k:,k:],N**(-1/3))
    m = p2.shape[1]+p4.shape[1]
    X = np.zeros((len(T),m))
    X[:k,:p2.shape[1]] = p2
    X[k:,p2.shape[1]:] = p4
    Q = np.linalg.qr(X,mode='complete')[0][:,m:]
    A,B,C,D = X.T@T@X,X.T@T@Q,Q.T@T@X,Q.T@T@Q
    S = D-C @ np.linalg.solve(A,B)
    yp = X.T @ Y
    y = Q.T @ Y-C @ np.linalg.solve(A,yp)
    const = yp @ np.linalg.solve(A,yp)
    th = Q.T @ (par[:,None]*Q)
    rows = []
    for z in (0.,0.01,0.001):
        u = np.linalg.solve(T+z*np.eye(len(T)),Y)
        w = np.linalg.solve(T+z*Q@Q.T,Y)
        v = np.linalg.solve(S+z*np.eye(len(S)),y)
        full,static = Y@u,Y@w
        # Compare (466), the exact width difference, and the signed derivative
        # against direct differentiation of the original partially shifted solve.
        deriv = Y @ np.linalg.solve(T+z*Q@Q.T,Q@(Q.T@w))
        errors = [abs(static-const-y@th@v),
                  abs(static-full-z*(X.T@(par*u))@(X.T@w)),
                  abs(deriv-v@th@v)]
        if order >= 96:
            assert max(errors) < 1e-9 and leak < 1e-8
        rows.append(dict(z=z,full=float(full),static=float(static),
                         signed=float(v@th@v),without_reversal=float(v@v),
                         errors=list(map(float,errors))))
    return dict(N=N,M=1,epsilon=eps,order=order,quadratic_leak=float(leak),
                total=len(T),static_two=p2.shape[1],static_four=p4.shape[1],
                projected_source_norm=float(np.linalg.norm(yp)),constant=float(const),
                odd_source_norm=float(np.linalg.norm(y-th@y)/2),rows=rows)


if __name__ == '__main__':
    print(json.dumps([check(n,k) for n in (4,5) for k in (64,96,128)],indent=2))
