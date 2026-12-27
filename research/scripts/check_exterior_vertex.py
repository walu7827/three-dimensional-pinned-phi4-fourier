"""Exact tensor substitutions and zero/positive-width heat in a degree-six
Galerkin compression with original Gibbs inner product, single column only."""
import json
from functools import lru_cache
import numpy as np
from check_layer_momentum_return import model,powers


def run(n,e,order):
    T,p,j,b=model(n,e,order)
    q=powers(n,6); deg=np.array(list(map(sum,q))); ix={a:i for i,a in enumerate(q)}
    x,w=np.polynomial.hermite.hermgauss(order);x*=np.sqrt(2);w*=np.exp(-e*x**4/4)
    kern=np.exp(-.5*(x[:,None]-x)**2)
    v=w*x[None,:]**np.arange(13)[:,None]
    @lru_cache(None)
    def col(a):
        if len(a)==1:return v[a[0]]
        return (col(a[:-1])@kern)*v[a[-1]]
    norm=col((0,)*n).sum()
    @lru_cache(None)
    def moment(a):return 0. if sum(a)%2 else col(a).sum()/norm
    G=np.array([[moment(tuple(i+j for i,j in zip(a,h))) for a in q] for h in q])
    L=np.linalg.cholesky(G); C=np.linalg.inv(L).T
    K=np.eye(n)+np.diff(np.eye(n),axis=0).T@np.diff(np.eye(n),axis=0)
    c=np.diag(np.linalg.inv(K))
    for _ in range(100):c=.5*(c+np.diag(np.linalg.inv(K+3*e*np.diag(c))))
    reg=1./(np.diag(K)[[0,-1]]+3*e*c[[0,-1]])
    sub=np.zeros_like(L)
    for colidx,u in enumerate(q):
        a=list(u);a[1]+=a[0];a[-2]+=a[-1];a[0]=a[-1]=0
        sub[ix[tuple(a)],colidx]=reg[0]**u[0]*reg[1]**u[-1]
    chip=L.T@sub@C
    def projection(d):
        pos=p[j==d]; z=np.zeros((len(pos),len(pos)))
        for key in np.unique(pos,axis=0):
            if key[0] or key[-1]:continue
            i=np.flatnonzero((key==pos).all(1));h=np.flatnonzero(deg==d-sum(key))
            z[np.ix_(i,i)]=chip[np.ix_(h,h)]
        return z
    i4=np.flatnonzero(j==4);i6=np.flatnonzero(j==6)
    U=T[np.ix_(i6,i4)]; a=p[i4];h=p[i6]
    near=U*((a[:,0][None,:]>h[:,0,None])|(a[:,-1][None,:]>h[:,-1,None]))
    bulk=U-near; P4=projection(4);P6=projection(6)
    err=np.max(abs(P6@bulk-bulk@P4));assert err<5e-11
    core=bulk@P4
    rm=U-core
    S=T.copy();S[np.ix_(i6,i4)]-=rm;S[np.ix_(i4,i6)]+=rm.T
    rows=[]
    for z in (0.,.09):
        def sol(t,g):return np.linalg.solve(t+z*np.eye(len(t)),g)
        y=sol(S,b); x=sol(T.T,b);exact=b@(sol(T,b)-y)
        paired=x[i4]@rm.T@y[i6]-x[i6]@rm@y[i4]
        assert abs(exact-paired)<3e-12
        rows.append(dict(z=z,original_heat=float(.5-b@sol(T,b)),core_only_heat=float(.5-b@y),
                         ordinary_resolvent_difference=float(exact),pairing_error=float(abs(exact-paired))))
    return dict(layers=n,epsilon=e,nodes=order,commute_max=float(err),
                bulk_frobenius=float(np.linalg.norm(bulk)),spectators_removed_frobenius=float(np.linalg.norm(bulk-core)),
                rows=rows)
if __name__=='__main__':print(json.dumps([run(3,.22,100),run(4,.22,100),run(4,.22,120)],indent=2))
