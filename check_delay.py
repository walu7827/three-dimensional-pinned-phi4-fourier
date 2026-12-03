"""Auxiliary checks. Exact scalar endpoint moments and harmonic returns.
No phi^4 trajectory is approximated here. Use OPENBLAS_NUM_THREADS=1.
"""
from fractions import Fraction as F
from math import comb, factorial
import json
import numpy as np



def pulse(d):
    # Only the first nonzero front derivative is one, interval length one.
    N = 2*d+2
    j = N-2
    def leg(k, i):
        if i > k:
            return 0
        return (-1)**(k-i)*comb(k,i)*comb(k+i,i)
    # int w phi = phi'(0)
    w = [sum((2*k+1)*leg(k,1)*leg(k,i) for k in range(N))
         for i in range(N)]
    for a in range(N):
        assert sum(F(x,i+a+1) for i,x in enumerate(w)) == (a == 1)
    norm2 = sum((2*k+1)*leg(k,1)**2 for k in range(N))
    assert norm2 == w[1]
    # R70 middle-half beta cutoff times t^j/j!. Compare only the
    # highest derivative on the prescribed layer, not the face cost.
    m = 4*d+12
    beta = factorial(2*m+1)//factorial(m)**2
    # u=2t-1/2 on [1/4,3/4]. Compute a common-denominator polynomial.
    # Expand (2u+1)^j times the integrated beta tail and differentiate.
    from math import lcm
    den = lcm(*range(m+1,2*m+2))
    v = [den]+[0]*m+[-beta*(-1)**i*comb(m,i)*(den//(m+i+1)) for i in range(m+1)]
    p = [0]*(len(v)+j)
    for i,x in enumerate(v):
        for a in range(j+1):
            p[i+a] += x*comb(j,a)*2**a
    h = [p[i]*factorial(i)//factorial(i-N) for i in range(N,len(p))]
    sq = [0]*(2*len(h)-1)
    for i,x in enumerate(h):
        for a,y in enumerate(h):
            sq[i+a] += x*y
    cost = sum(F(x,i+1) for i,x in enumerate(sq)) * F(2**(2*N),2*(den*4**j*factorial(j))**2)
    assert cost >= norm2
    return dict(depth=d,checked_moments=N,min_squared=norm2,
                cutoff_squared=float(cost),norm_ratio=float(cost/norm2)**0.5)


def matrices(n,pin,s):
    # One real transverse normal mode with unit Gaussian coordinates.
    m=n+1
    K=pin*np.eye(m)+np.diff(np.eye(m),axis=0).T@np.diff(np.eye(m),axis=0)
    lam,U=np.linalg.eigh(K)
    J=(U*np.sqrt(lam))@U.T
    Gamma=np.diag([1.]+[0.]*(m-2)+[1.])
    drift=np.block([[np.zeros_like(K),J],[-J,-Gamma]])
    obs=np.zeros_like(drift)
    obs[m,m],obs[-1,-1]=.5,-.5
    keep=np.eye(m)[s+1:n-s]
    zero=np.zeros_like(keep)
    rows=np.block([[keep@np.linalg.inv(J),zero],[zero,keep]])
    proj=rows.T@np.linalg.solve(rows@rows.T,rows)
    rev=np.diag([1.]*m+[-1.]*m)
    return drift,obs,proj,rev


def test(n,pin,s,rho):
    L,A,P,R=matrices(n,pin,s)
    lam,V=np.linalg.eig(L)
    W=np.linalg.inv(V)
    def res(z,x):
        y=W.T@((V.T@x@V)/(z-lam[:,None]-lam[None,:]))@W
        assert np.max(abs(y.imag))<1.e-11
        return y.real
    pair=lambda x,y: 2*np.sum(x*y)
    project=lambda x:P@x@P
    d=project(res(rho,A))
    x=d.copy()
    terms=[]
    for k in range(1,161):
        terms.append(rho*pair(R@d@R,x))
        x=project(rho*res(rho,x))
    # Independently solve for the intact and the projected feedback response.
    w=.6
    eye=np.eye(len(L))
    mat=rho*np.eye(L.size)-np.kron(L.T,eye)-np.kron(eye,L.T)-rho*w*np.kron(P,P)
    exact=pair(A,np.linalg.solve(mat,A.ravel()).reshape(A.shape))
    series=pair(A,res(rho,A))+sum(w**k*x for k,x in enumerate(terms,1))
    assert abs(series-exact)<1.e-11
    return dict(n=n,pin=pin,s=s,rho=rho,first=terms[:8],
                even=rho*pair((d+R@d@R)/2,(d+R@d@R)/2),
                odd=rho*pair((d-R@d@R)/2,(d-R@d@R)/2),
                series=series,direct=exact,abs_error=abs(series-exact),
                intact=pair(A,res(rho*(1-w),A)))


def inverse(a):
    # Exact Gauss-Jordan with a matrix product check.
    m=len(a)
    eye=np.array([[F(i==j) for j in range(m)] for i in range(m)],dtype=object)
    a=a+eye*0
    b=np.hstack([a,eye])
    for j in range(m):
        i=next(i for i in range(j,m) if b[i,j])
        b[[i,j]]=b[[j,i]]
        b[j]/=b[j,j]
        for i in range(m):
            if i!=j and b[i,j]:
                b[i]-=b[i,j]*b[j]
    out=b[:,m:]
    assert np.array_equal(a@out,eye)
    return out


def exact_mode(pin):
    # n=5, s=1. Work in unwhitened q,p. Use only symmetric forms.
    m=6
    I=np.eye(m,dtype=int).astype(object)
    O=0*I
    K=pin*I+np.diff(I,axis=0).T@np.diff(I,axis=0)
    Gamma=np.diag([1,0,0,0,0,1]).astype(object)
    L=np.block([[O,I],[-K,-Gamma]])
    C=np.block([[inverse(K),O],[O,I]])
    idx=[2,3,8,9]
    E=np.eye(2*m,dtype=int).astype(object)[idx]
    H=C@E.T@inverse(E@C@E.T)@E
    R=np.block([[I,O],[O,-I]])
    A=0*C
    A[m,m],A[-1,-1]=F(1,2),-F(1,2)
    rho=F(1,8)
    ii=np.triu_indices(2*m)
    def sym(v):
        out=0*C
        out[ii]=v
        out[ii[::-1]]=v
        return out
    basis=np.eye(len(ii[0]),dtype=int).astype(object)
    J=inverse(np.array([(rho*x-L.T@x-x@L)[ii] for x in map(sym,basis)]).T)
    def step(x):
        y=sym(J@x[ii])
        assert np.array_equal(rho*y-L.T@y-y@L,x)
        return H.T@y@H
    d=step(A)
    x=d
    c=[]
    for _ in range(4):
        c.append(2*rho*np.trace(R@d@R@C@x@C))
        x=rho*step(x)
    return c


def exact_slab():
    c=[exact_mode(pin) for pin in (1,4,7)]
    total=[(x+4*y+4*z)/9 for x,y,z in zip(*c)]
    for value,lo in zip(total,(-1319,-388,-38,17)):
        assert lo < 10**6*value < lo+1
    return dict(n=5,M=3,rho='1/8',s=1,mode_terms=[[str(v) for v in row] for row in c],
                total=list(map(str,total)),values=list(map(float,total)))


if __name__=='__main__':
    print(json.dumps(dict(exact=exact_slab(),pulses=[pulse(d) for d in (1,2,4,8,16,32)],
                          returns=[test(n,p,1,r) for n in (4,5,6,9)
                                   for p in (1,7) for r in (.125,1.,4.)]),indent=2))
