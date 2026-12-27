"""First physical quartic insertion in a section response on [s,2s].
Compare two impulse integrals with the differentiated covariance ODE at
the harmonic point. Only this first coefficient closes at second moments."""
import json
import numpy as np
from check_section_response import layer

def run(n,M,lab1,lab2,cut,ratio,steps):
    _,eps,c,K=layer(n,M);V=len(K);N=n+1;D=M*M;s=ratio*n
    xx=np.indices((M,M)).reshape(2,-1).T
    U=np.exp(2j*np.pi*(xx@xx.T)/M)/M
    def pick(name):
        mask={'all':np.ones(D,dtype=bool),'row':xx[:,0]==0,'zero':np.all(xx==0,axis=1)}[name]
        return (U[:,mask]@U[:,mask].conj().T).real
    E,F=pick(lab1),pick(lab2);sg=np.zeros((V,V));sg[:D,:D]=E;sg[-D:,-D:]=-E
    B=np.zeros(V);B[:D]=B[-D:]=1;Z=np.zeros_like(K);C=np.linalg.inv(K)
    A=np.block([[Z,np.eye(V)],[-K,-np.diag(B)]])
    sel=lambda j:np.eye(V)[j*D:(j+1)*D]
    J=-(sel(cut)+sel(cut+1)).T@F@(sel(cut+1)-sel(cut))/2
    noise=np.block([[Z,Z],[Z,sg]])
    dt=1/steps;half=round(s*steps);ns=2*half
    prop=np.eye(2*V);P=prop.copy()
    for j in range(1,13):
        P=P@(dt*A)/j;prop+=P
    W=np.vstack([C,Z]);xb=[];xf=[]
    def imp():
        q,p=np.split(W,2)
        xb.append(np.sum(p*(sg@p),axis=0)/M)
        xf.append(2*np.sum(p*(J@q),axis=0)/M)
    def deriv(Y,G):
        v=-3*eps*np.diag(Y[:V,:V])[:,None]*C
        J1=np.block([[Z,v.T],[v,Z]])
        return A@Y+Y@A.T+noise,A@G+G@A.T+J1
    Y=noise*0;G=Y.copy();reads=[0.]
    imp()
    for j in range(ns):
        a,b=deriv(Y,G);aa,bb=deriv(Y+dt/2*a,G+dt/2*b);aaa,bbb=deriv(Y+dt/2*aa,G+dt/2*bb)
        a4,b4=deriv(Y+dt*aaa,G+dt*bbb)
        Y+=dt/6*(a+2*aa+2*aaa+a4);G+=dt/6*(b+2*bb+2*bbb+b4)
        reads.append(np.sum(J*G[V:,:V])/D)
        W=prop@W;imp()
    def trap(v):return (v.sum(axis=0)-(v[0]+v[-1])/2)*dt
    xf=np.array(xf);prim=np.vstack([0*xf[:1],np.cumsum((xf[:-1]+xf[1:])*dt/2,axis=0)])
    ix=np.arange(ns+1);d=prim[ns-ix]-prim[np.maximum(half-ix,0)]
    cv=1.5*eps/s*trap((np.array(xb)*d).sum(1))
    direct=trap(np.array(reads)[half:])/s
    return [float(cv),float(direct)]
if __name__=='__main__':
    out=[]
    for n,M,a in [(3,2,0),(3,2,1),(4,3,1)]:
        for E,F,r in [('all','all',1),('zero','row',1),('row','zero',2)]:
            y=np.array(run(n,M,E,F,a,r,32));z=np.array(run(n,M,E,F,a,r,64))
            assert abs(z[0]-z[1]) < 3e-5
            out.append(dict(n=n,M=M,cut=a,source=E,reader=F,times=[r*n,2*r*n],impulse=z[0],
                            covariance_ode=z[1],fine_gap=abs(z[0]-z[1]),step_change=(y-z).tolist()))
    print(json.dumps(out,indent=2))
