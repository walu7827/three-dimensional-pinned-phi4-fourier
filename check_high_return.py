"""Finite algebra checks of (591), (600), (602) and (603)."""
import json
import numpy as np
from check_zero_width import gibbs_matrix


def span(X):
    U,s,_=np.linalg.svd(X,full_matrices=False)
    return U[:,s>1e-9]


def rotation(H,basis):
    N=len(H)
    H4=np.zeros((len(basis),len(basis)))
    idx={row[0][1]:i for i,row in enumerate(basis)}
    for j,pair in enumerate(basis):
        for sign,mon in pair:
            for pos,l in enumerate(mon):
                rest=mon[:pos]+mon[pos+1:]
                for m,c in ([(N+l,1.)] if l<N else enumerate(-H[l-N])):
                    key=tuple(sorted(rest+(m,)))
                    if key in idx:
                        H4[idx[key],j]+=sign*c
    return H4


def check(N,order,scale):
    eps=.2
    K,_,_,basis,k,gram,T,_,mat=gibbs_matrix(order,N,eps)
    chol=np.linalg.cholesky(gram)
    F=np.linalg.inv(chol)
    T=F@T@F.T
    b=(F@mat(basis,[[(.5,(N,N)),(-.5,(2*N-1,2*N-1))]]))[:,0]
    assert np.linalg.norm(b[k:])<1e-11
    b[k:]=0.
    q=basis[k:]
    par=np.array([(-1)**sum(i>=N for i in row[0][1]) for row in q])
    Kh=K.copy()
    for _ in range(100):
        Kh=K+3*eps*np.diag(np.diag(np.linalg.inv(Kh)))
    H4=rotation(Kh,q)
    ev,V=np.linalg.eig(H4)
    assert np.max(abs(ev.real))<1e-9 and np.linalg.cond(V)<1e8
    fast=abs(ev)>scale/(N-1)
    invfreq=np.zeros_like(ev)
    invfreq[fast]=1/ev[fast]
    partial=(V*invfreq)@np.linalg.inv(V)
    assert np.max(abs(partial.imag))<1e-9
    contact=[]
    removed=[]
    for pair in q:
        inds=pair[0][1]
        sites=[i%N for i in inds]
        contact.append(any(i in (N,2*N-1) for i in inds)
                       or any(inds.count(i)>=2 for i in range(N)))
        removed.append(any(s in (0,N-1) or sites.count(s)>=3 for s in sites))
    # The degree-ordered Cholesky factor implements the true orthogonal grade.
    O=chol[k:,k:].T
    low=V[:,~fast]
    U=span(O@np.column_stack((low.real,low.imag,partial.real[:,contact])))
    L=span(O[:,removed])
    cut=span(U-L@(L.T@U))
    W=cut@cut.T
    A,B,C,D=T[:k,:k],T[:k,k:],T[k:,:k],T[k:,k:]
    Rb=np.linalg.solve(A,b[:k])
    S=D-C@np.linalg.solve(A,B)
    y=C@Rb
    I=np.eye(len(S))
    Qfull=np.zeros_like(T)
    Qfull[k:,k:]=I
    Wfull=np.zeros_like(T)
    Wfull[k:,k:]=W
    G2=.5-b[:k]@Rb
    s0=.1
    base=np.linalg.inv(S+s0*W)
    short=cut.T@base@cut
    start=cut.T@base@y
    leakage=max(np.linalg.norm(W@y),np.linalg.norm(W@L),np.linalg.norm(W*par-par[:,None]*W))
    assert leakage<1e-9 and cut.shape[1]>0
    cases=[]
    for s in (0.,1.e-4,.01,.1):
        full=T+s*Wfull
        r=np.linalg.solve(full,b)
        adj=np.linalg.solve((T+s*Qfull).T,b)
        v=np.linalg.solve(S+s*W,y)
        w=W@v
        small=np.linalg.solve(np.eye(len(short))+(s-s0)*short,start)
        G=.5-b@r
        Gq=.5-b@adj
        signed=(par*w)@w
        errs=[abs(Gq-G-s*adj@((Qfull-Wfull)@r)),abs(G-G2+(par*y)@v),
              abs(signed-b@np.linalg.solve(full,Wfull@r)),
              np.linalg.norm(w-cut@small),np.linalg.norm(r[k:]+v)]
        assert max(errs)<1.e-9
        cases.append(dict(s=s, G=float(G), Gq=float(Gq), signed=float(signed),
                          norm_squared=float(w@w), errors=list(map(float,errs))))
    return dict(N=N,M=1,epsilon=eps,order=order,band=scale/(N-1),radius=0,face_depth=0,
                fourth=len(q),low=int(sum(~fast)),before=U.shape[1],kept=len(short),
                leakage=float(leakage),cases=cases)


if __name__=='__main__':
    print(json.dumps([check(N,m,t) for N in (4,5) for t in (.4,1.6) for m in (96,128)],indent=2))
