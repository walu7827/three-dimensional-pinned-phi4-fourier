"""Finite original Gibbs Galerkin check of time-weighted kinetic input, its
position primitive, and both endpoint pairings at zero width."""
import json
import numpy as np
from check_diagonal_heat import run as basis
from check_first_covariance import expm

def run(N,e,nodes,deg):
    T,p,j,b,cov,H,I,embed=basis(N,e,nodes,deg,basis_only=True)
    ind=range(N);eq=np.eye(N);zz=eq*0;sg=np.zeros(N);sg[0]=1;sg[-1]=-1
    D=np.diag(abs(sg));B=np.block([[zz,zz],[zz,np.diag(sg)]])
    A=np.block([[zz,eq],[-np.linalg.inv(cov),-D]])
    X=np.linalg.solve(np.kron(A.T,np.eye(2*N))+np.kron(np.eye(2*N),A.T),-B.ravel()).reshape(2*N,2*N)
    # Apply the polynomial in the original covariance basis; constant is excluded.
    z=I[0]*0;x=0*b
    for i in ind:
        for k in ind:
            x+=embed([(I[i]+I[k],X[i,k]/2)],z)+embed([(I[k],X[N+i,k])],I[i])
            x+=embed([(z,X[N+i,N+k]*(np.sqrt(2) if i==k else 1)/2)],I[i]+I[k])
    base=np.linalg.solve(T,b);u=(T@x)*(j==4);theta=(-1.)**p.sum(1);y=x-base
    def mx(v):return float(np.max(np.abs(v),initial=0))
    def q(v):return (theta*v)@np.linalg.solve(T,v)
    err=max(mx(T@x-b-u),abs(b@base-b@x-q(u)),mx(T@y-u))
    results=[];near=(sg!=0)
    for start,end in [(0.,.25),(.25,3.),(3.,None),(0.,None)]:
        E=expm(A*start);Z=E.T@X@E
        if end is not None:
            E=expm(A*end);Z-=E.T@X@E
        h=0*b;phi=0*b;low=0*b;Y=0*b;hp=0*b
        for i in ind:
            for k in ind:
                if not (near[i] or near[k]):continue
                a=e*Z[N+i,N+k];v=embed([(3*I[i],a)]+[(I[t],-a*H[i,t]) for t in ind],I[k])
                h+=v
                if near[k]:Y+=v;hp+=v
                else:
                    phi+=embed([(3*I[i]+I[k],-a),(I[i]+I[k],a*H[i,i])],z)
                    low+=embed([(I[t],-a*H[i,t]) for t in ind if t!=i],I[k])
                    Y+=embed([(2*I[i]+I[k],-3*a),(I[k],a*H[i,i])],I[i])
        direct=q(u)-q(u-h+low)
        predicted=2*(phi@u+(theta*Y)@y)-q(Y)
        touch=q(u)-q(u-hp)
        pred_touch=-2*(theta*hp)@base-q(hp)
        err=max(err,mx(h-low-T@phi-Y),mx(Y[p[:,near].sum(1)==0]),abs(direct-predicted),abs(touch-pred_touch))
        results.append(dict(start=start,end=end,near_p_only=float(touch),either_end_with_quadratic=float(direct),
                            remaining_quadratic_norm=float(np.linalg.norm(low))))
    assert err<3e-9,err
    return dict(layers=N,epsilon=e,degree=deg,nodes=nodes,identity_error=err,quartic_dc=float(q(u)),age_intervals=results)
if __name__=='__main__':print(json.dumps([run(*v) for v in [(3,.1,100,4),(4,.12,102,4),(3,.1,112,6)]],indent=2))
