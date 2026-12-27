"""Finite Gibbs checks of paired response, projection order and dual readout."""
import json
import numpy as np
from check_return_flux import slab_matrices
from grade_hermite import assemble

norm = np.linalg.norm


def test(n, top, eps, order):
    L, b, th, _, grades = slab_matrices(n, top, order, eps=eps, assemble=assemble)
    K, B = (n-1)*L, np.sqrt(n-1)*b
    s, V = np.linalg.eigh((K+K.T)/2)
    assert s.min() > -1.e-9
    X = (V*np.sqrt(np.where(s>1.e-10, s, 0.)))@V.T
    h = np.linalg.lstsq(X, B, rcond=1.e-10)[0]
    err = [norm(X.T@h-B), abs(h@h-.5)]
    u = np.linalg.solve(K, B)
    p = np.zeros_like(B)
    j = sum(grades==2)
    p[:j] = np.linalg.solve(K[:j, :j], B[:j])
    w = K@p-B
    gap = B@(p-u)
    I = np.eye(len(B))[:, grades==4]
    J = np.diag(th[grades==4])
    f = I.T@w
    Y = np.linalg.solve(K, I)
    E = X@Y
    D = E.T@E
    F = I.T@(th[:, None]*Y)
    err += [norm(I@f-w), norm(F-F.T), norm(J@F+F@J-2*D),
            norm(E.T@h-I.T@(th*p)+F@f),
            norm(E.T@(2*X@p-h)-I.T@p-F@J@f)]
    # In a square reference model the rectangular projection property still holds.
    k = sum(grades<top)
    A = K[:, :k]
    q, r = np.linalg.qr(A)
    dual = th[:, None]*(q@np.linalg.solve(r.T, (th[:, None]*I)[:k]))
    err += [norm(dual-th[:, None]*(q@(q.T@(th[:, None]*Y)))),
            norm((K@dual-I)[:k])]
    a, b = (f+J@f)/2, (f-J@f)/2
    x, y, t = norm(E@a)**2, norm(E@b)**2, a@F@b
    err += [abs(gap+x-y+2*t-w@(th*p))]
    lam, m, R = .025, .04, .85
    d, V = np.linalg.eigh(D)
    S = (V/np.sqrt(d+lam))@V.T
    P = V[:, d>m]@V[:, d>m].T
    U = E@S
    H = U.T@h
    C = S@(F-J@D)@S
    T = J+C
    z = np.linalg.solve(S, f)
    r = S@(I.T@(th*p)+lam*J@f)
    c, V = np.linalg.eigh((C+C.T)/2)
    Q = V[:, abs(c)<=R]@V[:, abs(c)<=R].T
    pred = -U@np.linalg.solve(T, Q@P@H)
    read = -(Q@P@H)@np.linalg.solve(T, Q@P@H)
    weak = norm(h)*np.sqrt(m/(m+lam))
    large = norm(h)/np.hypot(1, R)
    err += [norm(T@z+H-r), norm(T@T-np.eye(len(f))-C@C),
            max(0., norm(z-Q@z)-norm(H-r)/np.hypot(1, R)),
            max(0., norm(X@(p-u)-pred)-norm(r)-weak-large),
            max(0., abs(gap-read)-norm(h)*(norm(r)+2*weak+large))]
    plus = np.diag(J)>0
    l, vals, rt = np.linalg.svd(C[np.ix_(plus, ~plus)], full_matrices=True)
    aa, bb = l.T@(P@H)[plus], rt@(P@H)[~plus]
    size = max(len(aa), len(bb))
    aa, bb, vals = [np.pad(v, (0, size-len(v))) for v in (aa, bb, vals)]
    terms = (bb**2-aa**2-2*vals*aa*bb)/(1+vals**2)
    err += [abs(read-terms[vals<=R].sum()),
            max(0., abs(terms[vals>R]).sum()-norm(P@H)**2/np.hypot(1, R))]
    # Repeat with just the two actual columns. Test the exact identity (1069).
    W = np.stack([a/norm(a), b/norm(b)], axis=1)
    lp, lm = lam*norm(a)**2, lam*norm(b)**2
    cc = abs(t)/np.sqrt((x+lp)*(y+lm))
    scale = 1/np.sqrt(np.diag(W.T@D@W)+lam)
    rhs = scale*(W.T@(E.T@h-I.T@(th*p)-lam*J@f))
    err += [abs((1+cc**2)*(x+y+lp+lm)-rhs@rhs)]
    assert max(err)<1.e-8 and max(abs(c))>R
    return dict(layers=n, top=top, epsilon=eps, order=order, gap=float(gap),
                pure=float(y-x), mixed=float(-2*t), shift=float(w@(th*p)),
                paired_c=float(cc), weak_cut=m, lam=lam, cross_cut=R,
                removed=int(sum(abs(c)>R)), commutator=float(norm(P@Q-Q@P)),
                read=float(read), max_error=float(max(err)))


if __name__ == '__main__':
    cases = [test(n, j, e, order) for n, j, e in [(2, 8, .2), (3, 6, .2), (3, 6, .12)]
             for order in (96, 128)]
    change = max(abs(a[k]-b[k]) for a, b in zip(cases[::2], cases[1::2])
                 for k in ('gap', 'pure', 'mixed', 'paired_c', 'read'))
    assert change < 1.e-8
    print(json.dumps(dict(cases=cases, max_change=change), indent=2))
