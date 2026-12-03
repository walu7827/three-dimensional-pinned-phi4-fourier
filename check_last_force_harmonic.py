"""R103 linear holdout. Exact Gaussian quadratic variances, no trajectory sampling."""
import json
import numpy as np
from check_last_force import operators


def one(n,m,tau,N,ix,iy):
    b=8; kappa=.10
    (w,S,*_,bases),=operators(n,m,tau,N,kappa,b,(ix,iy))[0]
    K=np.diag(np.full(n+1,7-2*np.cos(2*np.pi*ix/m)-2*np.cos(2*np.pi*iy/m)))
    K-=np.diag(np.ones(n),1)+np.diag(np.ones(n),-1);K[0,0]-=1;K[-1,-1]-=1
    I=np.eye(n+1);E=I[:,[0,-1]];B=np.vstack((0*E,E))
    A=np.block([[0*I,I],[-K,-E@E.T]])
    J=np.eye(len(A));h=tau/N;Z=np.linalg.inv(J-h*A/2)
    G=Z@(J+h*A/2);U=np.sqrt(2*h)*Z@B
    C=-np.sqrt(2*h)*B.T@(J+G)/2;D=np.eye(2)-np.sqrt(2*h)*B.T@U/2
    cov=np.zeros_like(A);cov[:n+1,:n+1]=np.linalg.inv(K);cov[n+1:,n+1:]=I
    assert np.max(abs(G@cov@G.T+U@U.T-cov))<2e-14
    eta=np.array([1.,-1.]);ss=eta[:,None]*eta[None,:]
    corr=N*(D**2*ss).sum()
    F=U
    for lag in range(1,N):
        corr+=(N-lag)*((C@F)**2*ss).sum();F=G@F
    # Reflection symmetry centers all signed heats. Output covariance is white.
    assert np.max(abs(C@cov@C.T+D@D.T-np.eye(2)))<2e-14
    assert np.max(abs(G@cov@C.T+U@D.T))<2e-14
    raw=(4*N-2*corr)/(16*tau)
    # Filtered block after state projection is a quadratic of this block's input only.
    B0=abs(w)[:,None,None]**2*np.diag(eta)-(S.conj().transpose(0,2,1)*eta)@S
    v=[];sign=[]
    rev=(-np.arange(N))%N
    phase=np.exp(2j*np.pi*np.arange(N)/N)
    for side,Q in enumerate(bases):
        z=np.zeros((N,2,Q.shape[1]),complex)
        z[:,side]=phase[:,None]*w[rev,None].conj()*Q[rev]
        v.append(z);sign.extend([-eta[side]]*Q.shape[1])
        v.append(S[:,side,:,None].conj()*Q[:,None,:]);sign.extend([eta[side]]*Q.shape[1])
    V=np.concatenate(v,axis=-1);sig=np.array(sign)
    VV=V.reshape(2*N,-1); gram=VV.conj().T@VV
    fsq=np.sum(abs(B0)**2)+2*np.sum(np.sum(V.conj()*(B0@V),axis=(0,1)).real*sig)
    fsq+=np.sum(abs(gram)**2*sig[:,None]*sig)
    if N<=151:
        dense=np.einsum('ti,tab->taib',np.eye(N),B0).reshape(2*N,2*N)
        dense+=(VV*sig)@VV.conj().T
        assert abs(np.sum(abs(dense)**2)-fsq)<1e-9
    GN=np.linalg.matrix_power(G,N); Sigma_inv=np.linalg.inv(cov)
    # Input/output isometry with the equilibrium state included. Future observability
    # summed to infinity telescopes to Sigma_inv, by stability of the finite slab.
    assert np.max(abs(G.T@Sigma_inv@G+C.T@C-Sigma_inv))<3e-14
    W=cov-GN@cov@GN.T
    squared=[]
    for waits in (0,1,4):
        A0=np.linalg.matrix_power(GN,waits)
        squared.append(float(np.trace(Sigma_inv@A0@W@A0.T)))
    assert min(squared)>-1e-12 and max(squared)<=2*(n+1)+1e-12
    return np.array([raw,fsq/(16*tau),np.sum(abs(B0)**2)/(16*tau),
                     sum(Q.shape[1] for Q in bases),*squared])


def run(n,m):
    result=[]
    for ratio in (3,12,48,96):
        tau=n*ratio;N=2*round(tau/.12/2)+1
        assoc={}
        for i in range(m):
            for j in range(m):
                key=round(float(np.cos(2*np.pi*i/m)+np.cos(2*np.pi*j/m)),10)
                if key not in assoc:assoc[key]=[i,j,0]
                assoc[key][2]+=1
        mean=sum(count*one(n,m,tau,N,i,j) for i,j,count in assoc.values())/m**2
        assert (mean[:3]>0).all()
        result.append(dict(tau_over_n=ratio,steps=N,V_full=mean[0],
                           V_after_endpoint_and_frequency_filters=mean[1],
                           V_free_cyclic_before_endpoint_projection=mean[2],
                           removed_directions_per_transverse_mode=mean[3],
                           all_future_linear_transfer_HS_squared_after_0_1_4_blocks=mean[4:].tolist(),
                           intermediate_rank_bound=2*(n+1)))
    return dict(n=n,M=m,kappa=.1,b=8,results=result)

if __name__=='__main__':
    print(json.dumps([run(3,3),run(5,4)],sort_keys=True,indent=2,allow_nan=False))
