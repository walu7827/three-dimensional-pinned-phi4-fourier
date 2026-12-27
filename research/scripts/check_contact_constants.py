"""Independent checks of half-space static covariance, kinetic wall weight,
and finite harmonic Langevin flux (a reference model, not anharmonic DC)."""
import json,numpy as np
def data(m,n):
    k=2*np.pi*np.arange(m)/m;h=2-2*np.cos(k);a=3+h[:,None]+h[None,:]
    S=2/(a+np.sqrt(a*a-4));W=2/(a+2+np.sqrt((a+2)**2-16))
    assert np.all(W<S/(1+S))
    q=2*np.pi*np.arange(512)/512
    wint=np.mean(2*np.sin(q)**2/(a[:,:,None]+2-4*np.cos(q)),axis=2)
    assert np.max(abs(wint-W))<1e-13
    out=dict(m=m,half_space=float(S.mean()),contact=float(2+2/S.mean()),
        reflection_resistance=float(2/W.mean()),strict_margin=float(2/W.mean()-2-2/S.mean()))
    if n:
        P=n+1;I=np.eye(P);delta=np.diff(I,axis=0);D=np.zeros_like(I);D[0,0]=D[-1,-1]=1
        force=np.zeros((2*P,2*P));force[P,P]=1;force[-1,-1]=-1
        obs=[];errors=[]
        for b in a.flat:
            K=(b-2)*I+delta.T@delta
            A=np.block([[0*I,I],[-K,-D]]);v,U=np.linalg.eig(A);V=np.linalg.inv(U)
            cov=(-U@((V@force@V.T)/(v[:,None]+v[None,:]))@U.T).real
            obs.append([.5-cov[P,P],np.linalg.inv(K[1:,1:])[0,0]])
            errors.append(np.linalg.norm(A@cov+cov@A.T+force))
        J,C=np.mean(obs,axis=0)
        out.update(n=n,harmonic_slab_resistance=float(1/J),harmonic_conditional_face=float(C),largest_lyapunov_error=max(errors))
    return out
if __name__=='__main__':print(json.dumps([data(4,6),data(4,12),data(6,16),data(16,0),data(32,0),data(64,0)],indent=2))
