"""Two pairs of distinct frequency bins at the true first insertion.
Integrate both arms with the complete two-face drift and compare with the
temperature covariance ODE for the marked, Wick ordered quartic potential."""
import json
import numpy as np
from check_section_response import layer

def run(n,M,cut,width,gap,steps):
    _,e,_,K=layer(n,M);D=M*M;V=len(K);C=np.linalg.inv(K);z=0*K;I=np.eye(V)
    mass,U=np.linalg.eigh(K);bins=np.floor((np.sqrt(mass)+.037)/width).astype(int)
    used=np.unique(bins);P=np.array([U[:,bins==g]@U[:,bins==g].T for g in used])
    g,h=np.where(np.triu((abs(used[:,None]-used)>=gap),1))
    E=np.zeros(V);E[:D]=1;E[-D:]=-1
    A=np.block([[z,I],[-K,-np.diag(abs(E))]]);Z=np.block([[z,z],[z,np.diag(E)]])
    sel=lambda j:I[j*D:(j+1)*D]
    J=-(sel(cut)+sel(cut+1)).T@(sel(cut+1)-sel(cut))/2
    P0=np.eye(2*V);u=P0.copy();dt=1/steps
    for j in range(1,13):u=u@(dt*A)/j;P0+=u
    W=np.concatenate([C@P,0*P],axis=1);Y=0*Z;H=np.zeros((2,2*V,2*V));xb=[];xf=[];r=[]
    def record():
        q,p=np.split(W,2,axis=1);pj=J@q
        xb.append(np.concatenate([np.sum(p*(E[:,None]*p),1),np.sum(p[g]*(E[:,None]*p[h]),1)])/M)
        xf.append(np.concatenate([2*np.sum(p*pj,1),np.sum(p[g]*pj[h]+p[h]*pj[g],1)])/M)
        r.append((J*H[:,V:,:V]).sum((1,2))/D)
    def rhs(Y,H):
        B=P@Y[:V,:V]
        vd=np.diagonal(B@P,axis1=1,axis2=2);vc=np.diagonal(B[g]@P[h],axis1=1,axis2=2)
        f0=(P[g]@(vd[h,:,None]*P[g])+P[h]@(vd[g,:,None]*P[h])).sum(0)
        f1=(P[g]@(vc[:,:,None]*P[h])).sum(0);F=-3*e*np.array([f0,2*(f1+f1.T)])@C
        dH=A@H+H@A.T;dH[:,V:,:V]+=F;dH[:,:V,V:]+=F.transpose(0,2,1)
        return A@Y+Y@A.T+Z,dH
    s=n;ns=2*s*steps;record()
    for _ in range(ns):
        a,b=rhs(Y,H);c,d=rhs(Y+dt/2*a,H+dt/2*b);f,j=rhs(Y+dt/2*c,H+dt/2*d)
        k,l=rhs(Y+dt*f,H+dt*j);Y+=dt/6*(a+2*c+2*f+k);H+=dt/6*(b+2*d+2*j+l)
        W=P0@W;record()
    def trap(a):return dt*(a.sum(0)-(a[0]+a[-1])/2)
    xf=np.array(xf);off=np.concatenate([0*xf[:1],np.cumsum(dt*(xf[:-1]+xf[1:])/2,axis=0)])
    ix=np.arange(ns+1);Yt=off[ns-ix]-off[np.maximum(ns//2-ix,0)];X=np.asarray(xb);k=len(P)
    vals=np.stack([(X[:,g]*Yt[:,h]+X[:,h]*Yt[:,g]).sum((1,2)),4*(X[:,k:]*Yt[:,k:]).sum((1,2))],1)
    return 1.5*e/s*trap(vals),trap(np.asarray(r)[ns//2:])/s,len(g)
if __name__=='__main__':
    out=[]
    for n,M,cut,w,gap in [(3,2,0,.43,1),(3,2,1,.43,3),(3,3,1,.36,1),(4,2,1,.36,3)]:
        a,b,_=run(n,M,cut,w,gap,24);c,d,k=run(n,M,cut,w,gap,48)
        assert np.max(abs(c-d))<1e-6,(c,d)
        out.append(dict(n=n,M=M,cut=cut,width=w,minimum_bin_gap=gap,pairs=k,steps_per_time=[24,48],
                   columns=['direct','exchange'],impulse=c.tolist(),covariance=d.tolist(),
                   coarse_minus_fine=np.stack([a-c,b-d]).tolist()))
    print(json.dumps(out,indent=2))
