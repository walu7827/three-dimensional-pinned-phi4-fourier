"""R107. Finite damped harmonic resolvent and local four-wave matrix checks."""
import json
import numpy as np
from check_interior_heat import reference


def slab(n,m):
    K,Kh,c,A,C,err=reference(n,m,n**-.5)
    V=len(K);I=np.eye(2*V);E=I[:,V:];B=np.vstack((np.linalg.inv(Kh),np.zeros_like(Kh)))
    algebra=np.max(abs(A@B+E));res=0.;add=0.
    for w1,w2 in ((1.2,-1.2),(1.14,-1.21),(2.2,-2.201),(2.8,2.2)):
        def columns(w):
            R=np.linalg.inv(1j*w*I-A)
            return R@E,R@B
        d1,b1=columns(w1);d2,b2=columns(w2)
        res=max(res,np.max(abs(d1-B+1j*w1*b1)),np.max(abs(d2-B+1j*w2*b2)))
        # Two scalar incoming rows terminating at the same actual site.
        i=np.arange(V)
        row1=(11*i+5)%(2*V);row2=(7*i+1)%(2*V)
        a1=b1[row1,i];a2=b2[row2,i]
        val=(d1-B)[row1,i]*a2+a1*(d2-B)[row2,i]
        add=max(add,np.max(abs(val+1j*(w1+w2)*a1*a2)))
    assert max(res,add,algebra)<1e-10
    return dict(n=n,M=m,drift_identity=float(algebra),resolvent_identity=float(res),paired_derivative=float(add))


def pair(m):
    p=np.indices((m,m)).reshape(2,-1).T;D=len(p);mass2=1+.5/np.sqrt(m)
    omega=lambda p: np.sqrt(mass2+4*np.sum(np.sin(np.pi*p/m)**2,axis=1))
    out=[]
    for k in ((0,0),(1,0),(m//3,m//4)):
        f=omega(p)-omega(np.array(k)-p)
        for eta in (.12,.04,.012):
            mask=(abs(f[:,None]-f[None,:])<=eta)/D
            # Equal edge, opposite signs. Zero offsets for both pairs.
            norm=np.linalg.svd(mask,compute_uv=False)[0]
            actual=np.linalg.svd(f[:,None]*mask,compute_uv=False)[0]
            if k==(0,0):assert abs(norm-1)<1e-12 and actual<1e-14
            out.append(dict(total=k,eta=eta,unweighted_norm=float(norm),force_weighted_norm=float(actual)))
    return dict(M=m,rows=out)


if __name__=='__main__':
    print(json.dumps(dict(linear_slab=[slab(3,3),slab(5,3)],transverse=[pair(12),pair(17)]),indent=2))
