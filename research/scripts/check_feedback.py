"""Finite Gibbs matrix checks for ROUND78_FEEDBACK. Use single-thread BLAS."""
import json
import argparse
import numpy as np
from check_return_flux import slab_matrices
from grade_hermite import assemble
from check_crossing_tail import exponential

solve, norm = np.linalg.solve, np.linalg.norm


def sym(a):
    return (a+a.T)/2


def wedge(a):
    return (a-a.T)/2


def case(N, top, order, eps, projection=False):
    data = {}

    def capture(n, d, q, e, K, basis, k):
        T, A, O = assemble(n, d, q, e, K, basis, k)
        # The degree-two coefficient matrix acts on raw
        # mirror differences. q_1 p_0 is the representative at these sizes.
        idx = [f[0][1] for f in basis[:k]].index((1, n))
        data['d'] = np.pad(-O[:, idx], (0, len(T)-k))
        data['num'] = np.array([sum(j in (n, 2*n-1) for j in f[0][1])
                                for f in basis])
        return T, A, O

    T, A, theta, _, deg = slab_matrices(N, top, order, eps=eps, assemble=capture)
    num = data['num']
    o, l, q = num == 0, num == 1, num >= 2
    low = deg[l] == 2
    I = np.eye(sum(l))
    H = -wedge(T[o][:, o])
    C, B = T[o][:, l].T, T[l][:, q].T
    Z = T[q][:, q]
    F, d = B.T@A[q], data['d'][l]
    J = np.diag(-theta[l])
    M = T[l][:, l]+B.T@solve(Z, B)
    errors = []

    def eq(x):
        errors.append(float(norm(x)))

    eq(sym(T)-np.diag(num))
    eq(A@A-1)
    eq(Z@A[q]-2*A[q])
    eq(Z.T@A[q]-2*A[q])
    eq(J@d-d)
    eq(B@d)
    eq(B[~(num[q] == 2)][:, low])
    eq(Z@B[:, low]-2*B[:, low])
    eq(Z.T@B[:, low]-2*B[:, low])
    eig, V = np.linalg.eigh(1j*H)
    null = abs(eig) < 1.e-9
    U, s, _ = np.linalg.svd(C@V[:, null].real@V[:, null].real.T+
                            C@V[:, null].imag@V[:, null].imag.T, full_matrices=True)
    rank = int(sum(s > 1.e-9))
    E = U[:, rank:]
    eq(E.T@(F-d))
    eq(E.T@C@V[:, null])
    lam, r = .025, .0125

    def load(phase):
        value = (C@V*phase)@(C@V).conj().T
        eq(value.imag/(1+norm(value.real)))
        return value.real
    zero = np.zeros_like(eig, dtype=complex)
    zero[~null] = 1/(1j*eig[~null])
    positive = 1/(lam+1j*eig)
    hybrid = positive.copy()
    hybrid.imag[abs(eig) > r] = zero.imag[abs(eig) > r]
    L, Lp, Lt = map(load, [zero, positive, hybrid])
    if projection:
        # Non-asymptotic diagnostic thresholds. Include a second cut above
        # the first nonzero frozen frequency to exercise both pieces of X.
        t, cutoff, sigma = 3., 2., .5
        tail = exponential(-t*Z)-exponential(-(t+1)*Z)
        Rt = solve(Z, np.eye(len(Z))-solve(Z, tail))
        Mt = T[l][:, l]+B.T@Rt@B
        Md = Mt*(low[:, None] == low[None, :])
        a0 = E@solve(E.T@(Md+L)@E, E.T)
        vals, dirs = np.linalg.eigh(sym(Lp))
        keep = vals > cutoff
        big = (dirs[:, keep]*vals[keep])@dirs[:, keep].T
        cases = []
        for radius in [r, 1.05*min(abs(eig[~null]))]:
            band = abs(eig) <= radius
            phases = np.where(band, 1j*positive.imag, zero)
            common = Md+wedge(load(phases))
            Rplus = solve(common+big, I)
            delta = a0-Rplus
            x = C@V[:, band]
            cols = solve(common, np.column_stack((x.real, x.imag, dirs[:, keep])))
            basis, sv, _ = np.linalg.svd(cols, full_matrices=False)
            basis = basis[:, sv > 1.e-9]
            Py = basis@basis.T
            Uc, sc, _ = np.linalg.svd(Py@C@V[:, null], full_matrices=False)
            fast = Uc[:, sc > sigma]
            small = Py-(fast@fast.conj().T).real
            eq(delta-Py@delta@J@Py@J)
            eq(max(0., norm(delta, 2)-1))
            eq(max(0., norm((Py-small)@delta, 2)-
                   np.sqrt(lam*(1+cutoff))/sigma))
            cases.append(dict(radius=float(radius), dim=len(I), Y=basis.shape[1],
                              removed=fast.shape[1], mass=float(d@Py@d/4),
                              remaining_mass=float(d@small@d/4),
                              exact=float(d@delta@d/4),
                              remaining=float(d@small@delta@J@small@d/4)))
        assert max(errors) < 1.e-8
        return dict(layers=N, degree=top, eps=eps, order=order, t=t,
                    cutoff=cutoff, sigma=sigma, width=lam, checks=cases,
                    error=max(errors))
    eq(J@Lt@J-Lt.T)
    eq(sym(Lt)-sym(Lp))

    def current(mat, sub, force):
        return sub@solve(sub.T@mat@sub, sub.T@force)
    vals, ref = [], []
    for width, sub, shift in [(0., E, L), (lam, I, Lp)]:
        full = T+np.diag(width*o)
        x = np.linalg.lstsq(full, A, rcond=1.e-12)[0]
        j = current(M+shift, sub, F)
        ref.append(j)
        eq(full@x-A)
        eq(j+2*x[l])
        eq(.25*F@j-(.5-A@x))
        eq(max(0., 1-np.linalg.eigvalsh(sym(sub.T@(M+shift)@sub))[0]))
        vals.append(float(F@j/4))
    missing = float(F@current(M+L, I, F)/4)
    omit_d = float(d@current(M+L, I, d)/4)
    off = float(norm(M[~low][:, low], 2))
    runs = []
    for t in [1., 3.]:
        # Integral over random terminal time in [t,t+1].
        tail = exponential(-t*Z)-exponential(-(t+1)*Z)
        R = solve(Z, np.eye(len(Z))-solve(Z, tail))
        Mt = T[l][:, l]+B.T@R@B
        et = np.exp(-2*t)
        perturb = []
        for old, sub, shift in zip(ref, [E, I], [L, Lp], strict=True):
            e = current(Mt+shift, sub, F)-old
            cost = np.sqrt(abs(e@(M+shift)@e))
            eq(max(0., cost-et*norm(F)/(1-et)))
            perturb.append(float(cost))
        Md = Mt*(low[:, None] == low[None, :])
        m = E.T@(Md+L)@E
        jm = E.T@J@E
        eq(jm@m@jm-m.T)
        f = E.T@d
        y = solve(m, f)
        # Independent even and odd tests from the positive-width solution.
        trial = E.T@current(Md+Lt, I, d)
        a, b = (trial+jm@trial)/2, (trial-jm@trial)/2
        D, K = sym(m), wedge(m)
        cost = lambda x: x@solve(D, x)
        left = 2*f@a-a@D@a-cost(K@a)
        right = b@D@b+cost(f-K@b)
        eq(max(0., left-f@y, f@y-right))
        eq(right-left-cost(f-D@a-K@b)-cost(D@b+K@a))
        runs.append(dict(t=t, memory_errors=perturb, static=float(f@y/4),
                         positive=float(d@current(Md+Lp, I, d)/4),
                         hybrid=float(d@current(Md+Lt, I, d)/4),
                         bounds=[float(left/4), float(right/4)]))
    assert max(errors) < 2.e-7, max(errors)
    return dict(layers=N, M=1, eps=eps, degree=top, order=order, width=lam,
                phase_cut=r, size=len(T), first=len(F), kernel=int(sum(null)),
                constraints=rank, min_freq=float(min(abs(eig[~null]))),
                smallest_constraint=float(s[rank-1]), off=off, values=vals,
                omit_constraint=missing, omit_on_d=omit_d,
                runs=runs, error=max(errors))


def hard():
    out = []
    for k in (1, 100, 10000):
        z = 2+1j*(2*np.pi*k+np.pi/2)
        hard = abs((np.exp(-z)/z).real)/(1/z).real
        soft = abs(((np.exp(-z)-np.exp(-2*z))/z**2).real)/(1/z).real
        assert soft <= np.exp(-2)
        out.append([k, float(hard), float(soft)])
    return out


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--projection', action='store_true')
    if parser.parse_args().projection:
        print(json.dumps([case(n, d, q, .2, projection=True)
                          for n, d in [(3, 6), (4, 4)] for q in (96, 128)],
                         indent=2, allow_nan=False))
        raise SystemExit
    cases = [case(n, d, q, eps) for n, d in [(3, 6), (4, 6)]
             for eps in (.2, .05) for q in (96, 128)]
    def flat(c):
        yield from c['values']
        for k in ['off', 'omit_constraint', 'omit_on_d']:
            yield c[k]
        for r in c['runs']:
            yield from r['memory_errors']
            yield from r['bounds']
            for k in ['static', 'positive', 'hybrid']:
                yield r[k]
    changes = []
    for a, b in zip(cases[::2], cases[1::2], strict=True):
        assert (a['kernel'], a['constraints']) == (b['kernel'], b['constraints'])
        changes.append(float(max(abs(np.subtract(list(flat(a)), list(flat(b)))))))
    assert max(changes) < 2.e-6, changes
    print(json.dumps(dict(cases=cases, change=max(changes), hard=hard()),
                     indent=2, allow_nan=False))
