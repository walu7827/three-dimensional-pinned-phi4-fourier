"""Exact harmonic dual-bath covariance and weights for the R134 signed current
test. Finite 3D boards. This does not replace the nonlinear stationary moments."""
import json
import numpy as np
from check_section_response import layer

def run(n,M):
    K,e,c,H=layer(n,M);C=np.linalg.inv(H);N=len(K);F=np.zeros(N);sg=F.copy()
    D=M*M;F[:D]=F[-D:]=1;sg[:D]=1;sg[-D:]=-1
    drift=np.block([[0*K,np.eye(N)],[-H,-np.diag(F)]])
    # Fourier block reduction avoids transverse degeneracies in a full eigenbasis.
    X=np.zeros((2*N,2*N));xx=np.indices((M,M)).reshape(2,-1).T
    for k in xx:
        u=np.exp(2j*np.pi*(xx@k)/M)/M
        f=np.kron(np.eye(n+1),u[:,None])
        sub=(f.conj().T@H@f).real;P=np.diag(F[::D]);T=np.block([[sub*0,np.eye(n+1)],[-sub,-P]])
        Z=T*0;Z[n+1:,n+1:]=np.diag(sg[::D]);lam,V=np.linalg.eig(T);U=np.linalg.inv(V)
        Y=(V@(-(U@Z@U.T)/(lam[:,None]+lam))@V.T).real
        for i in range(2):
            for j in range(2):
                X[i*N:(i+1)*N,j*N:(j+1)*N]+=(f@Y[i*(n+1):(i+1)*(n+1),j*(n+1):(j+1)*(n+1)]@f.conj().T).real
    Z=0*X;Z[N:,N:]=np.diag(sg);res=np.max(abs(drift@X+X@drift.T+Z))
    flux=.5-X[N,N];a=-X[N:,:N];normalized=6/D
    weight=sg[:,None]*C**3;np.fill_diagonal(weight,0)
    near=normalized*sum(weight[i,i+D]*a[i,i+D]+weight[N-D+i,N-2*D+i]*a[N-D+i,N-2*D+i] for i in range(D))
    full=normalized*np.sum(weight*a)
    assert res<1e-9 and abs(a[0,D]-flux)<1e-9 and abs(near-12*C[0,D]**3*flux)<1e-10
    return dict(n=n,M=M,epsilon=e,G_H=float(flux),adjacent=float(a[0,D]),weighted_sum=float(full),
                axial_neighbor=float(near),remainder=float(full-near),lyapunov_error=float(res))
if __name__=='__main__':print(json.dumps([run(n,M) for n,M in [(3,2),(5,3),(7,4),(9,5)]],indent=2))
