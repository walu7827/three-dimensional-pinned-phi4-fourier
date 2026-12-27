"""Check the triangular Duhamel formula independently in time and as an
augmented exponential, on a true Gibbs Galerkin matrix and a singular low block."""
import json
import numpy as np
from check_sixth_galerkin_return import make
from check_first_covariance import expm

def primitive(T,b,t):
    n=len(b);Z=np.zeros((n+1,n+1));Z[:n,:n]=-T;Z[:n,n]=b
    return expm(t*Z)[:n,n]

def tri(T,b,t):
    n=len(b);Z=np.zeros((n+2,n+2));Z[:n,:n]=-T;Z[:n,n]=b;Z[n,n+1]=1.
    return float(b@expm(t*Z)[:n,n+1]/t)

def run():
    T,_,p,b,k=make(1.,.25,160);b[k[2]:]=0.;m=len(b)
    # Test a real parity-preserving selection of *matrix entries* of the arm.
    # This single-column board cannot test transverse counting.
    W=np.zeros((m,m));J,I=np.indices((k[6]-k[4],k[4]-k[2]))
    W[k[4]:k[6],k[2]:k[4]]=np.where(((2*I+J)%5==1)&(p[k[4]:k[6],None]*p[None,k[2]:k[4]]<0),T[k[4]:k[6],k[2]:k[4]],0)
    E=W-W.T;S=T-E;norm=np.linalg.norm(W,2);rows=[]
    a,w=np.polynomial.legendre.leggauss(32)
    for t in [.5,2.,5.]:
        x=tri(T,b,t)-tri(S,b,t)
        y=-sum(wi*(primitive(T.T,b,t*(1-ai)/2)@E@primitive(S,b,t*(1+ai)/2))/2 for ai,wi in zip(a,w))
        lim=np.pi*t*norm*.5/16
        assert abs(x-y)<3e-12 and abs(x)<=lim
        rows.append(dict(time=t,direct=x,duhamel=y,upper_bound=lim))
    A=np.diag([1.,0.]);U=np.array([[1.,1.],[.5,0.]])
    T=np.block([[A,-U.T],[U,np.eye(2)]]);b=np.array([1.,0.,0.,0.]);u=np.r_[0.,0.,U@np.linalg.pinv(A)@b[:2]]
    R=np.linalg.inv(T);null_return=R[2:,2:]@U[:,1]
    direct=b@R@b-1.;via=-u@R@u
    assert abs(direct-via)<1e-12 and abs(via)>.001 and np.linalg.norm(null_return)<1e-12 and np.linalg.norm(U[:,1]@R[2:,2:])<1e-12
    return dict(real_galerkin_rows=rows,singular_example=dict(direct=direct,via=via,kernel_response_norm=np.linalg.norm(null_return)))
if __name__=='__main__':print(json.dumps(run(),indent=2))
