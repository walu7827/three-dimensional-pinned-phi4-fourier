"""Rational Taylor certificates for the harmonic comparison on the two small slabs.
No transcendental routines enter the sign assertions. Arithmetic is exact to the
separately bounded Taylor remainder. Floats are only used for the printed summaries.
"""
import json
from collections import Counter
from fractions import Fraction as F
from math import factorial
import numpy as np


def eye(n):
    return np.eye(n,dtype=object)


def inverse(a):
    n=len(a)
    x=np.hstack([a.copy(),eye(n)])
    for i in range(n):
        # Positive definite leading principal minors.
        x[i]=x[i]*F(1,int(x[i,i])) if isinstance(x[i,i],int) else x[i]*(F(1)/x[i,i])
        for j in range(n):
            if i!=j:
                x[j]=x[j]-x[i]*x[j,i]
    y=x[:,n:]
    assert np.array_equal(a@y,eye(n))
    return y


def term(n,pin,t):
    N=n+1
    diff=np.diff(eye(N),axis=0)
    K=pin*eye(N)+diff.T@diff
    gamma=eye(N)
    gamma[1:-1,1:-1]=0
    B=np.block([[0*K,eye(N)],[-K,-gamma]])
    A=0*B
    A[N,N]=1
    A[-1,-1]=-1
    degree=40*t+64
    # Integral of exp(s B^T) A exp(s B). Common denominator (degree+1)!.
    X=A.copy()
    acc=t*X
    for k in range(1,degree+1):
        X=B.T@X+X@B
        acc=(k+1)*acc+(t**(k+1))*X
    X=acc*F(1,factorial(degree+1))
    err=F(2*t*(10*t)**(degree+1),factorial(degree+2))
    assert err*(4*t+err)/(4*t)<F(1,10**25)
    sign=np.array([1]*N+[-1]*N,dtype=object)
    Y=sign[:,None]*X*sign[None,:]
    even=(X+Y)*F(1,2)
    odd=(X-Y)*F(1,2)
    C=np.block([[inverse(K),0*K],[0*K,eye(N)]])
    def pair(V):
        a,b=even@V,odd@V
        return np.array([sum((a*a.T).flat),sum((b*b.T).flat)],dtype=object)*F(1,4*t)
    full=pair(C)
    result=[full]
    for d in (0,1):
        i=slice(d+1,N-1-d)
        j=slice(N+d+1,2*N-1-d)
        G=C.copy()
        G[i,i]-=inverse(K[i,i])
        G[j,j]-=eye(N-2*(d+1))
        result.append(full-pair(G))
    return np.array(result,dtype=object)


def slab(n,m):
    # Eigenvalues of the two small transverse cycle Laplacians, with multiplicity.
    vals={3:[0,3,3],4:[0,2,4,2]}[m]
    counts=Counter(1+x+y for x in vals for y in vals)
    rows=[]
    for t in (1,n,3*n):
        values=sum(mult*term(n,k,t) for k,mult in counts.items())*F(1,m*m)
        assert all(isinstance(x,F) for x in values.flat)
        row=dict(time=t)
        for name,(p,q) in zip(('full','remaining0','remaining1'),values):
            diff=p-q
            assert abs(diff)>F(1,10**10)
            if name=='remaining1':
                assert (diff>0)==(t==1)
            row[name]=dict(even=float(p),odd=float(q),signed=float(diff))
        rows.append(row)
    return dict(n=n,M=m,multiplicities=dict(counts),rows=rows)


if __name__=='__main__':
    print(json.dumps([slab(4,3),slab(6,4)],indent=2))
