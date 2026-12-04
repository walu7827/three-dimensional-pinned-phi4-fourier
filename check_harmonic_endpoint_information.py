"""Conditional Fisher information in exact two-bath harmonic transitions.
The drift contrast changes the two frictions and fixes the noise amplitude.
It is used only to read the endpoint projection of the physical heat martingale."""
import json
import numpy as np

def case(n,mass,R):
    N=n+1;t=n*R;K=mass*np.eye(N)+np.diff(np.eye(N),axis=0).T@np.diff(np.eye(N),axis=0)
    w,U=np.linalg.eigh(K);root=(U*np.sqrt(w))@U.T
    B=np.eye(2*N)[:,[N,2*N-1]];H=(B*[1,-1])@B.T
    A=np.block([[root*0,root],[-root,root*0]])-B@B.T
    def em(A):
        a,V=np.linalg.eig(A);X=np.linalg.inv(V)
        return ((V*np.exp(t*a))@X).real
    def stat(A,Q):
        a,V=np.linalg.eig(A);X=np.linalg.inv(V)
        return (V@(-(X@Q@X.T)/(a[:,None]+a[None,:]))@V.T).real
    a,V=np.linalg.eig(A);X=np.linalg.inv(V);F=em(A)
    diff=a[:,None]-a[None,:];fd=np.empty_like(diff);mask=abs(diff)>1e-12
    f=np.exp(t*a);fd[mask]=((f[:,None]-f[None,:])[mask])/diff[mask]
    fd[~mask]=np.broadcast_to(t*f[:,None],fd.shape)[~mask]
    dF=(V@(fd*(X@H@V))@X).real
    S1=stat(A,2*H);I=np.eye(2*N);C=I-F@F.T
    dC=S1-F@S1@F.T-dF@F.T-F@dF.T
    # Independent differentiated endpoints using two perturbed stationary Grams.
    def pair(h):
        Ah=A+h*H;Fh=em(Ah);Sh=stat(Ah,2*B@B.T)
        return Fh,Sh-Fh@Sh@Fh.T
    h=2e-5;lo=pair(-h);hi=pair(h)
    assert min(np.linalg.eigvalsh(C))>1e-8
    def info(dF,dC):
        ev,W=np.linalg.eigh(C);Z=(W*ev**-.5)@W.T
        return (np.sum((Z@dF)**2)+.5*np.sum((Z@dC@Z)**2))/(2*t)
    val=info(dF,dC);num=info(*[(x-y)/(2*h) for x,y in zip(hi,lo)])
    assert abs(val-num)<2e-7 and 0<=val<=min(.5,4*N/t)+1e-7
    return dict(n=n,mass=mass,segment_in_crossings=R,endpoint_prediction_variance=val,
                martingale_variance=.5,rank_bound=4*N/t,finite_difference_error=abs(val-num))
if __name__=='__main__':
    print(json.dumps([case(n,m,R) for n in (3,6,9) for m in (1,4,9)
                      for R in (6,12,24,48)],indent=2))
