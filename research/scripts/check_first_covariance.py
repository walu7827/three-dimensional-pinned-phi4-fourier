"""R114 (2772). Compare exact polynomial Duhamel propagation with covariance integration.
The initial position law on these one-column boards is the quartic Gibbs law.
Both generators used to propagate a single insertion close on the indicated degrees.
"""
import json
import numpy as np
from check_zero_width import gibbs_matrix


def expm(a):
    power = max(0, int(np.ceil(np.log2(max(1., np.linalg.norm(a, np.inf) * 2)))))
    b = a / (2.**power)
    out = term = np.eye(len(a))
    for j in range(1, 25):
        term = (term @ b) / j
        out = out + term
    for _ in range(power):
        out = out @ out
    return out


def check(N, order, eps=.2):
    K, _, Sigmaq, basis, k, gram, _, op, mat = gibbs_matrix(order, N, eps)
    n = N - 1
    L = np.linalg.inv(np.linalg.cholesky(gram))
    low = L[:k, :k]
    c = np.diag(np.linalg.inv(K))
    for _ in range(110):
        H = K + np.diag(3*eps*c)
        c = np.diag(np.linalg.inv(H))
    def hart(poly):
        terms = []
        for fac, ix in poly:
            for j, h in enumerate(ix):
                left = ix[:j] + ix[j+1:]
                if h < N:
                    terms.append((-fac, left+(h+N,)))
                    continue
                a = h-N
                terms.extend((fac*H[a,b], left+(b,)) for b in np.flatnonzero(H[a]))
                if a in (0,n):
                    terms.append((fac, ix))
                    if h in left:
                        t = left.index(h)
                        terms.append((-fac*left.count(h), left[:t]+left[t+1:]))
        return terms
    hh = L @ mat(basis, [hart(b) for b in basis]) @ L.T
    force = L @ mat(basis, [op(b, True) for b in basis[:k]]) @ low.T - hh[:, :k]
    zeros = np.zeros((k, len(hh)))
    block = -np.block([[hh, force], [zeros, hh[:k, :k]]])
    parity = np.array([(-1.)**sum(i>=N for i in b[0][1]) for b in basis])
    tblock = np.r_[parity, parity[:k]]
    Bpoly = [(-np.sqrt(n)/2,(N,N)), (np.sqrt(n)/2,(2*N-1,2*N-1))]
    u = (L @ mat(basis, [Bpoly]))[:,0]
    G = np.zeros((2*N, 2*N))
    terms = []
    for a in range(n):
        for p in (a+N, a+N+1):
            for j,sign in [(a,1.),(a+1,-1.)]:
                fac = sign*np.sqrt(n)/(2*n)
                terms.append((fac, (p,j)))
                G[p,j] += fac/2
                G[j,p] += fac/2
    current = (low @ mat(basis[:k], [terms]))[:,0]
    left = np.r_[u,np.zeros(k)]
    right = np.r_[np.zeros(len(hh)),current]
    eye = np.eye(N)
    blank = np.zeros_like(eye)
    drag = np.diag(np.r_[1., np.zeros(N-2), 1.])
    A = np.block([[blank, eye], [-H,-drag]])
    th = np.r_[np.ones(N), -np.ones(N)]
    ref = np.block([[np.linalg.inv(H),blank],[blank,eye]])
    actual = np.block([[Sigmaq,blank],[blank,eye]])
    Xi = np.zeros_like(ref)
    Xi[N,N], Xi[-1,-1] = -np.sqrt(n), np.sqrt(n)
    times = [.63*n,1.17*n]
    nodes, weights = np.polynomial.legendre.leggauss(32)
    answer = []
    for dirs in [(1,-1),(-1,1)]:
        drifts = [A if d==1 else th[:,None]*A*th for d in dirs]
        blocks = [block if d==1 else tblock[:,None]*block*tblock for d in dirs]
        exact = left @ expm(times[0]*blocks[0]) @ expm(times[1]*blocks[1]) @ right
        gaussian = true = 0.
        for j in range(2):
            before = np.eye(2*N) if j==0 else expm(times[0]*drifts[0])
            after = np.eye(2*N) if j==1 else expm(times[1]*drifts[1])
            for node,weight in zip(nodes, weights):
                t = (1+node)*times[j]/2
                pre = expm(t*drifts[j]) @ before
                post = after @ expm((times[j]-t)*drifts[j])
                X = pre @ Xi @ pre.T
                S = ref + pre @ (actual-ref) @ pre.T
                Y = post.T @ G @ post
                diagqp = lambda a: np.diag(a[:N,N:])
                scale = -3*eps*dirs[j]*times[j]*weight
                gaussian += scale * np.diag(X)[:N] @ diagqp(ref@Y)
                true += scale * (np.diag(S-ref)[:N] @ diagqp(X@Y)
                                 + np.diag(X)[:N] @ diagqp(S@Y))
        err = float(abs(exact-true))
        assert err < 3.e-10,(N,dirs,exact,true,err)
        answer.append(dict(directions=dirs, polynomial=float(exact), covariance=float(true),
                           harmonic_covariance_only=float(gaussian), absolute_error=err))
    return dict(N=N,M=1,epsilon=eps,order=order,physical_durations=times,
                covariance_op_difference=float(np.linalg.norm(actual-ref,2)),results=answer)

if __name__ == '__main__':
    print(json.dumps([check(3,80),check(3,96),check(4,104),check(4,128)],indent=2))
