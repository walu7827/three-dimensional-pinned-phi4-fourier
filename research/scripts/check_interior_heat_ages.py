"""Harmonic same-bath preparations. Exact transverse Fourier reduction measures
both interior quadratic-label coefficients, without truncating either bath."""
import json
import numpy as np
from check_first_covariance import expm
def run(n,M):
    e=n**-.5;L=n+1;D=M*M;I=np.eye(L);K=I+np.diff(I,axis=0).T@np.diff(I,axis=0)
    z=np.cos(2*np.pi*np.arange(M)/M);mass=np.round((4-2*z[:,None]-2*z).ravel(),12)
    val,cnt=np.unique(mass,return_counts=True)
    c=np.ones(L)*.2
    for _ in range(100):
        upd=sum(w*np.linalg.inv(K+l*I+3*e*np.diag(c)).diagonal() for l,w in zip(val,cnt))/D
        if np.max(abs(upd-c))<1e-14:break
        c=(c+upd)/2
    sg=np.zeros(L);sg[0]=1;sg[-1]=-1
    depths=[0,1,2,min(4,(n-2)//2)];depths=sorted(set(depths))
    times=[.25,1.,2.,float(n)];data=np.zeros((len(times),len(depths),2))
    for l,w in zip(val,cnt):
        H=K+l*I+3*e*np.diag(c);lam,V=np.linalg.eigh(H);Z=0*I
        A=np.block([[Z,I],[-H,-np.diag(abs(sg))]])
        for j,t in enumerate(times):
            P=expm(t*A)[L:];k=P[:,L:].T@(sg[:,None]*P[:,L:])/M
            m=P[:,L:].T@(sg[:,None]*P[:,:L])/M
            om=V@((V.T@(m-m.T)@V)/(lam[:,None]+lam))@V.T
            for h,d in enumerate(depths):
                keep=np.minimum(np.arange(L),np.arange(L)[::-1])>d
                for g,f in enumerate((k,om)):data[j,h,g]+=w*np.sum(f[keep][:,keep]**2)
    return dict(n=n,M=M,eps=e,depth=depths,t=times,interior_kinetic_and_rotation_HS=np.sqrt(data).tolist())
if __name__=='__main__':print(json.dumps([run(n,m) for n,m in [(8,5),(16,9),(24,13)]],indent=2))
