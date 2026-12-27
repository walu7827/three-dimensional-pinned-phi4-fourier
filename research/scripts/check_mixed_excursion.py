"""Signed first quartic excursion of the physical two-face heat. Wick
contractions on actual three-dimensional Hartree slabs, all nine arm pairings."""
import json
import numpy as np
from check_section_response import layer
from check_first_covariance import expm
def run(n,M,steps,t=None,*,bare_coefficient=False):
    if t is None:t=float(n)
    K,e,c,H=layer(n,M);N=len(K);C=np.linalg.inv(H);I=np.eye(N);D=M*M
    if bare_coefficient:
        H=K;C=np.linalg.inv(K);e=1.
    eta=np.zeros(N);eta[:D]=1;eta[-D:]=-1;Z=0*I
    drift=np.block([[Z,I],[-H,-np.diag(abs(eta))]])
    E=expm(drift*t/(2*steps));advance=E@E;cov=np.block([[C,Z],[Z,I]])
    lam,V=np.linalg.eigh(H);groups=[[],[],[]];X=[];jet=maxerr=0.
    for _ in range(steps):
        pp,pq=E[N:,N:],E[N:,:N]
        L=pp.T@(eta[:,None]*pq)/M;kin=pp.T@(eta[:,None]*pp)/M
        om=V@((V.T@(L-L.T)@V)/(lam[:,None]+lam))@V.T
        rot=om@H;grad=L-rot
        maxerr=max(maxerr,np.max(abs(grad-grad.T)))
        for a,b in zip(groups,(kin,grad,rot)):a.append(b)
        X.append(cov@E.T);E=advance@E
    B=np.array(groups);ans=np.zeros((3,3));whole=0.;g=np.arange(steps)
    for s,Y in enumerate(X):
        Q=Y[:N,:N];sq=Q*Q;cube=sq*Q
        w=np.maximum(0,1-(g[:,None]+g[None,:]+s+1.5)/steps)
        for i,sa in enumerate((N,0,0)):
            for j,sb in enumerate((N,0,0)):
                A=Y[sa:sa+N,sb:sb+N];R=Y[:N,sb:sb+N];S=Y[sa:sa+N,:N]
                images=6*(cube@B[j]@A.T)+18*((sq*(R@B[j].transpose(0,2,1)))@S.T)
                vals=B[i].reshape(steps,-1)@images.reshape(steps,-1).T
                ans[i,j]-=(-1 if i==0 else 1)*np.sum(w*vals)
        # Sum the arms before contraction to test all cross allocations.
        for i,(sa,bi) in enumerate(((N,B[0]),(0,B[1]+B[2]))):
            for sb,bj in [(N,B[0]),(0,B[1]+B[2])]:
                A=Y[sa:sa+N,sb:sb+N];R=Y[:N,sb:sb+N];S=Y[sa:sa+N,:N]
                images=6*(cube@bj@A.T)+18*((sq*(R@bj.transpose(0,2,1)))@S.T)
                whole-=(-1 if i==0 else 1)*np.sum(w*(bi.reshape(steps,-1)@images.reshape(steps,-1).T))
    ans*=e**2*(t/steps)**3;whole*=e**2*(t/steps)**3
    assert maxerr<1e-12 and abs(whole-ans.sum())<1e-12 and np.max(abs(ans-ans.T))<1e-11
    return dict(n=n,M=M,t=t,steps=steps,epsilon=e,order=['kinetic','gradient','rotation'],full=float(whole),
        entries=ans.tolist(),involving_rotation=float(ans[2].sum()+ans[:,2].sum()-ans[2,2]))
if __name__=='__main__':print(json.dumps([run(n,m,z) for n,m in [(2,2),(3,2),(4,3)] for z in (16,32,64)],indent=2))
