"""Exact transverse multiplicities, and the full signed first section insertion
restricted to equal masses or common bins. Gaussian ODE and impulse integrals."""
import json
from collections import Counter
import numpy as np
from check_face_band_edges import mass_groups
from check_section_response import layer

def counts(M):
    keys=mass_groups(M);D=M*M;g=Counter(keys);p=np.array(list(g.values()))/D
    return dict(M=M,largest=float(max(p)),moments=[float(sum(p**k)) for k in (2,3,4)],
                nonzero_moments=[sum((v/D)**k for b,v in g.items() if any(b)) for k in (2,3,4)])
def run(n,M,cut,width,steps):
    _,eps,c,_=layer(n,M);N=n+1;D=M*M;delta=np.diff(np.eye(N),axis=0)
    f=np.zeros(N);f[0]=f[-1]=1.;bc=np.zeros(N);bc[0]=1;bc[-1]=-1
    keys=mass_groups(M);groups=list(dict.fromkeys(keys))
    def data(b):
        idx=keys.index(b);x,y=divmod(idx,M);mu=5-2*np.cos(2*np.pi*x/M)-2*np.cos(2*np.pi*y/M)
        H=mu*np.eye(N)+delta.T@delta+3*eps*np.diag(c[::D]);C=np.linalg.inv(H);z=0*C
        A=np.block([[z,np.eye(N)],[-H,-np.diag(f)]])
        return mu,C,A,np.vstack([C,z])
    mus,C,A,W=map(np.array,zip(*(data(b) for b in groups)));mult=np.array([keys.count(b) for b in groups])
    # Shift bins away from algebraic endpoints to avoid rounding labels.
    bins=np.floor((mus+.173)/width) if width else np.arange(len(mus))
    mask=bins[:,None]==bins[None,:];S=(mask*mult[None,:])/D
    ts=n;ns=2*ts*steps;dt=1/steps;P=np.broadcast_to(np.eye(2*N),A.shape).copy();p=P.copy()
    for l in range(1,13):p=p@(dt*A)/l;P+=p
    Y=A*0;G=A*0;Z=0*A;Z[:,N:,N:]=np.diag(bc);xb=[];xf=[];read=[]
    def append():
        q,v=np.split(W,2,axis=1)
        xb.append(v[:,0]**2-v[:,-1]**2)
        xf.append(-(v[:,cut]+v[:,cut+1])*(q[:,cut+1]-q[:,cut]))
        J=G[:,N+cut]+G[:,N+cut+1]
        read.append(-np.dot(mult,J[:,cut+1]-J[:,cut])/(2*D))
    def rhs(y,g):
        V=S@np.diagonal(y[:,:N,:N],axis1=1,axis2=2);B=Z*0
        B[:,N:,:N]=-3*eps*V[:,:,None]*C;B[:,:N,N:]=B[:,N:,:N].swapaxes(1,2)
        return A@y+y@A.swapaxes(1,2)+Z,A@g+g@A.swapaxes(1,2)+B
    append()
    for _ in range(ns):
        y,g=rhs(Y,G);z,h=rhs(Y+dt*y/2,G+dt*g/2);a,b=rhs(Y+dt*z/2,G+dt*h/2);j,k=rhs(Y+dt*a,G+dt*b)
        Y+=dt/6*(y+2*z+2*a+j);G+=dt/6*(g+2*h+2*b+k);W=P@W;append()
    def trap(x):return dt*(sum(x)-(x[0]+x[-1])/2)
    xf=np.array(xf);z=np.concatenate([xf[:1]*0,np.cumsum(dt*(xf[1:]+xf[:-1])/2,axis=0)])
    ix=np.arange(ns+1);inc=z[ns-ix]-z[np.maximum(ns//2-ix,0)]
    vals=np.einsum('tgj,g,gl,tlj,l->t',np.array(xb),mult,mask,inc,mult,optimize=True)/D**2
    return np.array([1.5*eps/ts*trap(vals),trap(np.array(read)[ns//2:])/ts]),float(np.sum(mask*mult[:,None]*mult[None,:])/D**2)
if __name__=='__main__':
    rows=[]
    for n,M,cut in [(3,2,0),(3,4,1),(4,5,1)]:
        for width in [0.,1.6,12.]:
            a,_=run(n,M,cut,width,32);v,p=run(n,M,cut,width,64)
            assert abs(v[0]-v[1])<1e-6
            rows.append(dict(n=n,M=M,cut=cut,width=width,pair_fraction=p,impulse=float(v[0]),ode=float(v[1]),
                             coarse_minus_fine=(a-v).tolist()))
    print(json.dumps(dict(counts=[counts(m) for m in [5,8,15,24,32,45,60,96,127,128]],heat=rows),indent=2))
