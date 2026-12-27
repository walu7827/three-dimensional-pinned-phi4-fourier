"""Check the finite projection, degree stop and sign in (638)-(643).
Only the direct reference solve is Galerkin truncated. The residual polynomial
is formed with the untruncated action on degrees through d-2.
"""
from functools import lru_cache
from itertools import combinations_with_replacement as cwr, permutations
import json
import numpy as np
from check_crossing_tail import exponential


def slab_matrices(N, top, order, eps=.2, *, assemble=None):
    n=N-1
    I=np.eye(N)
    K=I+np.diff(I,axis=0).T@np.diff(I,axis=0)
    Kh=K.copy()
    for _ in range(100):
        Kh=K+3*eps*np.diag(np.diag(np.linalg.inv(Kh)))
    cov=np.eye(2*N)
    cov[:N,:N]=np.linalg.inv(Kh)
    # Only one transverse site. Integrate all q moments by Gibbs transfer.
    x,w=np.polynomial.hermite.hermgauss(order)
    x*=np.sqrt(2.)
    weights=[w*np.exp(-eps*x**4/4)*x**j for j in range(2*top+3)]
    link=np.exp(-.5*(x[:,None]-x[None,:])**2)
    @lru_cache(None)
    def qmoment(t):
        v=weights[t[0]]
        for i in t[1:]:
            v=(v@link)*weights[i]
        return v.sum()
    @lru_cache(None)
    def moment(t):
        z=1.
        for j in range(N,2*N):
            m=t.count(j)
            if m%2:
                return 0.
            for k in range(1,m,2):
                z*=k
        return z*qmoment(tuple(t.count(j) for j in range(N)))/qmoment((0,)*N)
    def mirror(t):
        return tuple(sorted(i//N*N+N-1-i%N for i in t))
    def basis(deg):
        return [[(1.,t),(-1.,mirror(t))] for t in cwr(range(2*N),deg) if t<mirror(t)]
    bdeg={j:basis(j) for j in range(2,top+1,2)}
    basis_all=sum(bdeg.values(),[])
    def size(j):
        return sum(len(bdeg[l]) for l in bdeg if l<=j)
    def act(mon,mode):
        # true T, highest harmonic L, or cubic raising part of L/epsilon
        for a,i in enumerate(mon):
            r=mon[:a]+mon[a+1:]
            if i<N:
                if mode!='raise':
                    yield (-1 if mode=='T' else 1),r+(N+i,)
                continue
            j=i-N
            if mode!='raise':
                for l,k in enumerate((K if mode=='T' else -Kh)[j]):
                    if k:
                        yield k,r+(l,)
                if j in (0,N-1):
                    yield (1 if mode=='T' else -1),mon
                    if mode=='T' and i in r:
                        yield -r.count(i),r[:r.index(i)]+r[r.index(i)+1:]
            if mode!='harm':
                yield (eps if mode=='T' else -1),r+(j,j,j)
    def op(f,mode):
        return [(c*m,tuple(sorted(t))) for c,u in f for m,t in act(u,mode)]
    def gram(left,right):
        return np.array([[sum(c*d*moment(tuple(sorted(i+j))) for c,i in f for d,j in g)
                          for g in right] for f in left])
    def highest(j,source,mode):
        index={f[0][1]:i for i,f in enumerate(bdeg[j])}
        mat=np.zeros((len(index),len(source)))
        for a,f in enumerate(source):
            for c,t in op(f,mode):
                if t in index:
                    mat[index[t],a]+=c
        return mat
    # Wick cross-pairing is exactly the factorial metric on top coefficients.
    def metric(j):
        def inner(i,t):
            return sum(np.prod([cov[a,b] for a,b in zip(i,h)]) for h in permutations(t))
        rows=bdeg[j]
        return np.array([[2*(inner(f[0][1],g[0][1])-inner(f[0][1],g[1][1]))
                          for g in rows] for f in rows])
    C4=highest(4,bdeg[4],'harm')
    R2=highest(4,bdeg[2],'raise')
    k=size(2)
    aug=np.zeros((len(C4)+k,)*2)
    aug[:-k,:-k]=C4
    aug[:-k,-k:]=R2
    D=np.linalg.solve(metric(2),R2.T@metric(4)@exponential(n*aug)[:-k,-k:])
    theta=np.array([(-1)**sum(i>=N for i in f[0][1]) for f in basis_all])
    grades=np.array([j for j in bdeg for _ in bdeg[j]])
    if assemble is not None:
        T,b,O=assemble(N,top,order,eps,K,basis_all,k)
        Ke=n*(T[:k,:k]+eps**2*O@D@np.linalg.inv(O))
        return T,b,theta,Ke,grades
    chol=np.linalg.cholesky(gram(basis_all,basis_all))
    U=np.linalg.inv(chol)
    T=U@gram(basis_all,[op(f,'T') for f in basis_all])@U.T
    b=(U@gram(basis_all,[[(.5,(N,N)),(-.5,(2*N-1,2*N-1))]]))[:,0]
    assert np.linalg.norm(b[k:])<1e-10
    b[k:]=0
    O=chol[:k,:k].T
    Ke=n*(T[:k,:k]+eps**2*O@D@np.linalg.inv(O))
    return T,b,theta,Ke,grades


def slab(N, top, order, eps=.2, *, exponent=0.):
    T,b,theta,Ke,grades=slab_matrices(N,top,order,eps)
    def size(j):
        return int(np.count_nonzero(grades<=j))
    n=N-1
    k=size(2)
    src=np.sqrt(n)*b[:k]
    # The full reference solve below does not enter Ke, f, p or the residual w.
    r=np.linalg.solve(T,b)
    G=.5-b@r
    rows=[]
    for d in range(4,top+1,2):
        h=size(d)
        M=n*T[:h,k:size(d-2)]
        E=n*T[:h,:k].copy()
        E[:k]-=Ke
        # (704): the quadratic block keeps weight one. At exponent zero
        # this is exactly the original unweighted projection (638).
        weight=np.array([np.exp(exponent*j/2) if j>2 else 1.
                         for j in grades[:h]])
        WM=weight[:,None]*M
        correct=np.linalg.lstsq(WM,-weight[:,None]*E,rcond=1e-12)[0] if M.size else np.zeros((0,k))
        defect=E+M@correct
        f=np.linalg.solve(Ke+defect[:k],src)
        p=correct@f
        w=defect[k:]@f
        trial=np.r_[f,p,np.zeros(len(b)-len(f)-len(p))]
        res=np.r_[src,w,np.zeros(len(b)-h)]
        reading=.5-src@f
        ret=(theta[k:h]*r[k:h])@w/np.sqrt(n)
        errors=[np.linalg.norm(n*T@trial-res),abs(G-reading-ret),
                np.linalg.norm(WM.T@(weight[:,None]*defect))/(1+np.linalg.norm(WM))]
        assert max(errors)<2e-8
        rows.append(dict(d=d,correction_dimension=len(p),readout=float(reading),
                         residual_norm=float(np.linalg.norm(w)),returned=float(ret),
                         errors=list(map(float,errors))))
        if exponent:
            rows[-1]['weighted_norm']=float(np.linalg.norm(weight[k:]*w))
            rows[-1]['dual_norm']=float(np.linalg.norm(r[k:h]/weight[k:]))
            assert abs(ret)*np.sqrt(n)<=rows[-1]['weighted_norm']*rows[-1]['dual_norm']+1.e-12
    return dict(N=N,M=1,top=top,eps=eps,order=order,dimension=len(T),galerkin=float(G),rows=rows)


if __name__=='__main__':
    print(json.dumps([slab(N,j,o) for N,j in [(2,10),(3,6)] for o in [96,128]],indent=2))
