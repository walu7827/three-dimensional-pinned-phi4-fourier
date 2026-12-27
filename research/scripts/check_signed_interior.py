"""Independently assemble the exact signed finite-time identity in a true Gibbs
Galerkin basis. Rates for a family of growing slabs are not tested here."""
import json
import numpy as np
from check_diagonal_heat import run as basis
from check_first_covariance import expm
def run(N,e,k,deg):
    T,p,j,b,cov,H,ids,emb=basis(N,e,k,deg,basis_only=True)
    th=(-1.)**p.sum(1);lo=j==2;x=0*b
    x[lo]=np.linalg.solve(T[np.ix_(lo,lo)],b[lo]);u=T@x-b
    xe=x*(th==1);xo=x-xe;ue=u*(th==1);uo=u-ue
    mx=lambda v:float(np.max(abs(v),initial=0.))
    D=p[:,[0,-1]].sum(1)
    g=.5-b@x;err=max(mx(u[lo]),mx(u[j>4]),mx(uo-T@xe+D*xe-D*xo));rows=[]
    R=np.linalg.solve(T,np.column_stack([b,ue,uo]));y,Re,Ro=R.T
    dc=.5-b@y;correct=-(ue@Re)+uo@Ro-2*ue@Ro
    err=max(err,abs(dc-g-correct))
    for t in [float(N-1),3.*(N-1),12.*(N-1)]:
        E=expm(-t*T);U=np.linalg.solve(T,np.eye(len(T))-E)/t;J=np.linalg.solve(T,np.eye(len(T))-U)
        heat=.5-b@J@b
        allq=(th*u)@J@u
        exact=g+(th*x)@(x-E@x)/t-2*(th*u)@U@x-allq
        square=ue@J@ue+2*ue@U@xo+xo@(xo-E@xo)/t
        err=max(err,abs(heat-exact),abs(allq-ue@J@ue+uo@J@uo-2*ue@J@uo))
        rows.append(dict(t=t,heat=float(heat),quadratic_dc=g,position_endpoint_square=float(square),
                         all_kinetic_self=float(uo@J@uo),signed_cross=float(2*ue@J@uo),reduction_remainder=float(heat-g+square)))
    assert err<2e-10 and all(s['position_endpoint_square']>-1e-12 for s in rows)
    return dict(layers=N,epsilon=e,degree=deg,order=k,identity_error=err,dc=float(dc),quadratic_dc=float(g),
                dc_position=float(ue@Re),dc_kinetic_self=float(uo@Ro),dc_signed_cross=float(2*ue@Ro),rows=rows)
if __name__=='__main__':print(json.dumps([run(*v) for v in [(3,.1,100,4),(3,.1,112,6),(4,.12,100,4)]],indent=2))
