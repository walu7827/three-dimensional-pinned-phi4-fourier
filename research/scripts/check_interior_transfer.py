"""Algebra checks for the edge correction, product return and weighted projection.

Run with OPENBLAS_NUM_THREADS=1. The projection uses the Gibbs moment assembly
in check_return_flux. No time series or convergence rate is fitted here.
"""
import itertools
import json
from fractions import Fraction as Q
import numpy as np
from check_face_return import leg
from check_return_flux import slab

SEED=460688
rng=np.random.default_rng(SEED)


def edge(N,q):
    # Exact arithmetic in (m_1,p) coordinates. Use a nonconstant mass.
    I=np.eye(N,dtype=int).astype(object)
    G=I[[0,-1]].T@I[[0,-1]]
    K=I+np.diff(I,axis=0).T@np.diff(I,axis=0)
    for i in range(N):
        K[i,i]+=Q(1+min(i,N-i-1),19)
    B=np.block([[0*I,-K],[I,-G]])
    P=[np.c_[0*I,G]]
    for _ in range(q+1):
        P.append(P[-1]@B)
    # For a positive R, combine the squares
    # |P_(l+1)/sqrt(R)+sqrt(R)*P_(l-1)|^2 with weights t_l.
    # Solve 2t_l-Rt_(l+1)-t_(l-1)/R=1 with zero endpoint values.
    R=Q(8)
    h=q+1
    t=[sum(Q(min(i,l)*(h-max(i,l)),h)*R**(i-l) for i in range(1,h))
       for l in range(h+1)]
    H=0*B
    squares=0*B
    for l in range(1,h):
        X=P[l-1].T@P[l]
        H+=t[l]*(X+X.T)
        V=P[l+1]+R*P[l-1]
        squares+=t[l]/R*(V.T@V)
    delta=t[q]/R
    assert 0<delta<Q(1,4)
    lhs=sum(X.T@X for X in P[:-1])
    rhs=(1+R*t[1])*(P[0].T@P[0])+delta*(P[h].T@P[h])+B.T@H+H@B
    assert np.all(lhs==rhs-squares)
    # Verify the derivative which pays the highest face derivative.
    # In these coordinates B^*G_energy+G_energy B=-2 Gamma follows
    # by block multiplication. The recurrence below uses the true metric.
    A=np.c_[K,I].copy()
    for i in range(N):
        A[i]=A[i]*Q(1,A[i,i])
        for l in range(N):
            if i!=l:
                A[l]=A[l]-A[l,i]*A[i]
    metric=np.block([[A[:,N:],0*I],[0*I,I]])
    V=np.linalg.matrix_power(B,h)
    correction=V.T@metric@V
    assert np.all(B.T@correction+correction@B==-2*(P[h].T@P[h]))
    return dict(N=N,q=q,delta=str(delta),face_cost=str(1+R*t[1]),exact=True)


def product(N,t):
    # Three new slots and three old ones. Keep all mixed permutations
    # separate from the all-new term, and retain U before S.
    I=np.eye(N)
    G=I[[0,-1]].T@I[[0,-1]]
    K=I+np.diff(I,axis=0).T@np.diff(I,axis=0)
    vals,O=np.linalg.eigh(K)
    R=(O*np.sqrt(vals))@O.T
    a=np.r_[np.linalg.inv(R),0*I]
    b=np.r_[0*I,I]
    B=np.block([[0*I,-R],[R,-G]])
    z,V=np.linalg.eig(B)
    U=((V*np.exp(t*z))@np.linalg.inv(V)).real
    S=rng.standard_normal(B.shape)
    S=np.eye(2*N)+.4*(S+S.T)/np.linalg.norm(S+S.T)
    F=rng.standard_normal((2*N,)*4)
    F=sum(F.transpose(p) for p in itertools.permutations(range(4)))
    F/=np.linalg.norm(F)
    X=np.einsum('ai,bi,ci,idef->abcdef',a,a,a,np.tensordot(b.T,F,axes=1))
    Y=X
    for M in (U,S):
        for i in range(6):
            Y=leg(M,Y,i)
    terms=[]
    for slots in itertools.combinations(range(6),3):
        p=slots+tuple(i for i in range(6) if i not in slots)
        terms.append((4**2*30/20)*np.vdot(X,Y.transpose(p)))
    def rhs(P):
        M=b@((a.T@P@a)**3)@b.T
        out=leg(M,F,0)
        for i in range(1,4):
            out=leg(P,out,i)
        return 24*np.vdot(F,out)
    err=abs(terms[0]-rhs(S@U))
    assert err<1.e-12
    return dict(N=N,time=t,all_new=float(terms[0]),mixed=float(sum(terms[1:])),
                error=float(err),reversed_order_error=float(abs(terms[0]-rhs(U@S))))


if __name__=='__main__':
    exponent=.35
    print(json.dumps(dict(seed=SEED,
        boundary=[edge(n,q) for n,q in ((4,1),(6,3),(8,5),(10,7))],
        product=[product(n,t) for n in (2,3) for t in (.13,1.7,4.)],
        exponent=exponent,
        projections=[slab(n,j,o,exponent=exponent) for n,j in ((2,10),(3,6))
                     for o in (96,128)]),indent=2))
