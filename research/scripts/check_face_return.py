"""Finite algebra checks for (652), (656) and the marked contraction in (659).

Only NumPy. No stochastic trajectory and no fit. Run with OPENBLAS_NUM_THREADS=1.
"""
import itertools
import json
import math
import numpy as np

SEED = 450652
rng = np.random.default_rng(SEED)


def check_boundary(N, shift):
    # One real transverse mode. Other legs evolve with the same open drift.
    I = np.eye(N)
    H = (shift + 2)*I - np.eye(N,k=1) - np.eye(N,k=-1)
    G = np.diag([1.] + [0.]*(N-2) + [1.])
    H -= G
    val,V = np.linalg.eigh(H)
    R = (V*np.sqrt(val)) @ V.T
    B = np.block([[0*I,-R],[R,-G]])
    C = np.kron(B,np.eye(2*N)) + np.kron(np.eye(2*N),B)
    S = np.diag(np.sqrt(np.maximum(0.,-2*np.diag(C))))
    Z = rng.standard_normal((2*N,len(C)))
    Z /= np.linalg.norm(Z)
    Y = B@Z + Z@C.T
    impulse = Z@S.T / np.sqrt(2*np.pi)
    def obs(X,xi):
        return np.linalg.solve(1j*xi*np.eye(len(C))-C,X.T).T@S.T / np.sqrt(2*np.pi)
    err = 0.
    for xi in (-60.,-2.41,0.,0.32,3.2,120.):
        z = obs(Z,xi)
        rhs = obs(Y,xi) + impulse
        err = max(err,np.linalg.norm(B@z+1j*xi*z-rhs))
        p = z[N:]
        fm,fp = R@rhs[:N],rhs[N:]
        err = max(err,np.linalg.norm((H-xi*xi*I-1j*xi*G)@p-1j*xi*fp+fm))
    # Integrate the time Gram exactly in the eigenbasis of C.
    ev,U = np.linalg.eig(C)
    assert ev.real.max()<0
    cols = S@U
    W = (cols.conj().T@cols)/(-ev.conj()[:,None]-ev[None,:])
    inv = np.linalg.inv(U)
    gram = inv.conj().T@W@inv
    iso = np.linalg.norm(gram-np.eye(len(C)),2)
    assert max(err,iso)<1e-9
    return dict(N=N,transverse_shift=shift,equations=float(err),isometry=float(iso))


def check_velocity():
    # Affine midpoint E=x(1+.2 cos k), O=x sin k. Apply the exact
    # derivative of (655) to a cut plane wave; the center sees no cutoff.
    l = np.arange(-10,11)
    I = np.eye(len(l))
    shift = np.eye(len(l),k=1)
    mid = (l[:,None]+l[None,:])/2
    E = mid*(I+.1*(shift+shift.T))
    iO = mid*.5*(shift-shift.T)
    err = 0.
    count = 0
    for a in (3.,5.4,11.):
        H = a*I-shift-shift.T
        B = np.block([[0*I,-H],[I,0*I]])
        A = np.block([[E,iO],[iO.T,(H@E+E@H)/2]])
        D = B.T@A+A@B
        for s,k in itertools.product((-1,1),(-2.3,-.4,0.,.8,2.9)):
            om = np.sqrt(a-2*np.cos(k))
            wave = np.exp(1j*k*l)/np.sqrt(2)
            u = np.r_[om*wave,-1j*s*wave]
            center = [10,31]
            # Return to energy coordinates before reading the diagonal.
            # For an affine coefficient the derivative is translation invariant.
            actual = np.vdot(u[center],(D@u)[center])
            expect = -s*np.sin(k)/om*(om**2*(1+.2*np.cos(k))+s*om*np.sin(k))
            err = max(err,abs(actual-expect))
            count += 1
    assert err<1e-11
    return dict(count=count,error=float(err))


def leg(M,X,i):
    return np.moveaxis(np.tensordot(M,X,axes=(1,i)),0,i)


def mark(A,X):
    return sum(leg(A,X,i) for i in range(X.ndim))


def check_marked(N,t):
    # Compare an explicit ordered six-leg sum to a single marked
    # three-leg kernel and the marked old legs. Keep U on every old leg.
    j = 4
    d = 2*N
    H = 3*np.eye(N)-np.eye(N,k=1)-np.eye(N,k=-1)
    G = np.diag([1.]+[0.]*(N-2)+[1.])
    H -= G
    h,Q = np.linalg.eigh(H)
    R = (Q*np.sqrt(h))@Q.T
    a = np.r_[np.linalg.inv(R),np.zeros_like(R)]
    b = np.r_[np.zeros_like(R),np.eye(N)]
    B = np.block([[0*R,-R],[R,-G]])
    z,V = np.linalg.eig(B)
    U = ((V*np.exp(t*z))@np.linalg.inv(V)).real
    A = rng.standard_normal((d,d))
    A = (A+A.T)/(2*np.linalg.norm(A))
    F = rng.standard_normal((d,)*j)
    F = sum(F.transpose(p) for p in itertools.permutations(range(j)))
    F /= np.linalg.norm(F)
    tail = np.tensordot(b.T,F,axes=1)
    X = np.einsum('ai,bi,ci,idef->abcdef',a,a,a,tail)
    propagated = X
    for i in range(j+2):
        propagated = leg(U,propagated,i)
    # With output triple fixed, enumerate every choice of input triple.
    Y = mark(A,propagated)
    full = fresh = mixed = 0.
    choices = list(itertools.combinations(range(j+2),3))
    scale = j*j*math.factorial(j+2)/math.factorial(j)/len(choices)
    for sel in choices:
        axes = sel+tuple(i for i in range(j+2) if i not in sel)
        value = scale*np.vdot(X,Y.transpose(axes))
        full += value
        if sel==(0,1,2):
            fresh += value
        else:
            mixed += value
    H0 = a.T@U@a
    H1 = a.T@A@U@a
    T0 = b@(H0**3)@b.T
    T1 = b@(3*H1*H0**2)@b.T
    rest = F
    for i in range(1,j):
        rest = leg(U,rest,i)
    old = sum(leg(A,rest,i) for i in range(1,j))
    rhs = 6*j*np.vdot(F,leg(T1,rest,0)+leg(T0,old,0))
    err = max(abs(fresh-rhs),abs(full-mixed-rhs))
    assert err<1e-11
    return dict(N=N,time=t,three_new=float(fresh),mixed=float(mixed),error=float(err))


if __name__=='__main__':
    print(json.dumps(dict(seed=SEED,
        boundary=[check_boundary(n,a) for n,a in ((2,1.),(3,2.3),(4,6.))],
        velocity=check_velocity(),
        marked=[check_marked(n,t) for n in (2,3) for t in (.13,1.7,4.)]),indent=2))
