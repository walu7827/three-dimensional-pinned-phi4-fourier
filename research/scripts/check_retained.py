"""Check (1447) from forward covariance propagation with a discrete symmetric clock.
Whitened harmonic coordinates only. No stochastic paths or limiting claim.
"""
import json
import numpy as np
from numpy.polynomial.legendre import leggauss
from check_refresh import expm


def run(n, pin, H, points):
    d=n+1
    diff=np.diff(np.eye(d),axis=0)
    val,U=np.linalg.eigh(pin*np.eye(d)+diff.T@diff)
    W=(U*np.sqrt(val))@U.T
    damp=np.diag([1.]+[0.]*(d-2)+[1.])
    B=np.block([[0*W,W],[-W,-damp]])
    g=np.array([1.]*d+[-1.]*d)
    flip=np.outer(g,g)
    mask=np.r_[np.ones(d),1-np.diag(damp)]
    keep=np.outer(mask,mask)
    A=np.zeros_like(B)
    A[d,d]=.5
    A[-1,-1]=-.5
    x,p=leggauss(points)
    u=H*(1+x)/2
    p=p/2
    # Conditional future polynomial, past covariance, and segment variance.
    # Integrate from t=0 independently of the retained-state recursion.
    lengths=H+u[None,:]-u[:,None]
    P=np.array([[expm(t*B) for t in row] for row in lengths])
    w0=np.zeros((points,2*d,2*d))
    v0=np.zeros_like(w0)
    var1=0.
    y,b=leggauss(64)
    for i in range(points):
        for j in range(points):
            t=lengths[i,j]
            for h,r in zip((1+y)*t/2,b*t/2):
                E=expm(h*B)
                w0[i]+=p[j]*r*keep*(E.T@A@E)
                v0[j]+=p[i]*r*keep*(E@A@E.T)
                var1+=4*p[i]*p[j]*(t-h)*r*np.sum(A*(E@A@E.T))
    def dot(a,b):
        return 2*np.einsum('i,ijk,ijk->',p,a,b)
    w,v=np.zeros_like(w0),np.zeros_like(v0)
    var=0.
    J={}
    res=[]
    err=0.
    for m in range(1,65):
        var+=var1+2*dot(v,w0)
        J[m]=var/(2*m*H)
        w=w0+keep*np.einsum('j,ijab->iab',p,P.swapaxes(-1,-2)@w[None,:,:,:]@P)
        v=v0+keep*np.einsum('i,ijab->jab',p,P@v[:,None,:,:]@P.swapaxes(-1,-2))
        err=max(err,float(np.max(abs(v-flip*w[::-1]))))
        if m in (1,2,4,8,16,32):
            res.append(dict(m=m,parity=dot(flip*w[::-1],w)/(2*m*H),
                            without_clock=dot(flip*w,w)/(2*m*H)))
    for row in res:
        m=row['m']
        row['direct']=J[2*m]-J[m]
        assert abs(row['direct']-row['parity'])<2e-11
    r=[a['parity'] for a in res]
    dyadic=(2*J[64]-J[32])-(2*J[2]-J[1])
    assert abs(dyadic-(-r[0]+sum(r[1:-1])+2*r[-1]))<2e-11
    assert err<2e-11
    return dict(n=n,pin=pin,H=H,nodes=points,reverse_error=err,dyadic=dyadic,rows=res)


if __name__=='__main__':
    print(json.dumps([run(n,pin,8.,k) for n,pin in ((2,1.),(3,7.)) for k in (12,24)],indent=2))
