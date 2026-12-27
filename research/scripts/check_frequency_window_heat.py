"""First insertion for the physical internal section, four legs in one full
frequency window. Both evolving arms use the unprojected two-face drift."""
import json,numpy as np
from check_section_response import layer

def run(n,M,cut,width,steps):
    _,e,_,K=layer(n,M);D=M*M;V=len(K);C=np.linalg.inv(K);z=0*K;I=np.eye(V)
    mass,U=np.linalg.eigh(K);bins=np.floor((np.sqrt(mass)+.037)/width).astype(int)
    P=np.array([U[:,bins==g]@U[:,bins==g].T for g in np.unique(bins)])
    E=np.zeros(V);E[:D]=1;E[-D:]=-1
    A=np.block([[z,I],[-K,-np.diag(abs(E))]]);Z=np.block([[z,z],[z,np.diag(E)]])
    sel=lambda j:I[j*D:(j+1)*D]
    J=-(sel(cut)+sel(cut+1)).T@(sel(cut+1)-sel(cut))/2
    P0=np.broadcast_to(np.eye(2*V),A.shape).copy();u=P0.copy();dt=1/steps
    for j in range(1,13):u=u@(dt*A)/j;P0+=u
    W=np.concatenate([C@P,0*P],axis=1);Y=0*Z;H=0*Z;xb=[];xf=[];r=[]
    def record():
        q,p=np.split(W,2,axis=1)
        xb.append(np.einsum('gau,a,gau->gu',p,E,p,optimize=True)/M)
        xf.append(2*np.einsum('gau,gau->gu',p,J@q)/M)
        r.append(np.sum(J*H[V:,:V])/D)
    def rhs(Y,H):
        v=np.diagonal(P@Y[:V,:V]@P,axis1=1,axis2=2)
        F=-3*e*np.sum(P@(v[:,:,None]*(P@C)),axis=0)
        return A@Y+Y@A.T+Z,A@H+H@A.T+np.block([[z,F.T],[F,z]])
    s=n;ns=2*s*steps;record()
    for _ in range(ns):
        a,b=rhs(Y,H);c,d=rhs(Y+dt/2*a,H+dt/2*b);f,g=rhs(Y+dt/2*c,H+dt/2*d)
        j,k=rhs(Y+dt*f,H+dt*g);Y+=dt/6*(a+2*c+2*f+j);H+=dt/6*(b+2*d+2*g+k)
        W=P0@W;record()
    def trap(a):return dt*(sum(a)-(a[0]+a[-1])/2)
    xf=np.array(xf);off=np.concatenate([0*xf[:1],np.cumsum(dt*(xf[:-1]+xf[1:])/2,axis=0)])
    ix=np.arange(ns+1);v=(np.array(xb)*(off[ns-ix]-off[np.maximum(ns//2-ix,0)])).sum((1,2))
    weights=np.diagonal(P,axis1=1,axis2=2)
    return np.array([1.5*e/s*trap(v),trap(np.asarray(r)[ns//2:])/s]),len(P),float((weights**2).sum(0).max())
if __name__=='__main__':
    out=[]
    for n,M,cut in [(3,2,0),(4,2,1),(3,3,1)]:
        for w in [.13,.44,8.]:
            a,_,_=run(n,M,cut,w,24);b,k,p=run(n,M,cut,w,48)
            assert abs(b[0]-b[1])<1e-6
            out.append(dict(n=n,M=M,cut=cut,width=w,bins=k,max_site_collision=p,impulse=float(b[0]),
                         covariance=float(b[1]),coarse_minus_fine=(a-b).tolist()))
    print(json.dumps(out,indent=2))
