"""Independent finite perturbations of the real Gibbs model, changes of the
quadratic compression included. Compare the coefficient in a single column."""
import json
import numpy as np
from check_layer_momentum_return import model
from check_first_covariance import expm
from check_mixed_excursion import run
def triangle(T,b,t):
    # Augmented system computes the triangle even if the compression has a kernel.
    N=len(T);A=np.zeros((N+2,N+2));A[:N,:N]=-T;A[:N,N]=b;A[-1,:N]=b
    return expm(t*A)[-1,N]/t
def solve(n,t):
    wick=[run(n,1,k,t,bare_coefficient=True)['full'] for k in [32,64,128]]
    exact=(4*wick[-1]-wick[-2])/3;stored=[]
    for e in [.02,.005,.00125,.0003125]:
        T,p,j,b=model(n+1,e,88,d=4);i=j==2
        stored.append((triangle(T[i][:,i],b[i],t)-triangle(T,b,t))/e**2)
    assert abs(stored[-1]-exact)<.012*abs(exact),(exact,stored)
    return dict(n=n,M=1,t=t,wick=wick,wick_richardson=exact,positive_epsilon=[.02,.005,.00125,.0003125],
        finite_gibbs_galerkin=stored)
if __name__=='__main__':print(json.dumps([solve(2,1.2),solve(2,2.)],indent=2))
