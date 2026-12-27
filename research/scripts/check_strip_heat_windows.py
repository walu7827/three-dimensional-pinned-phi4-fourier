"""Finite-window comparison on the same exact-Gibbs degree-six Galerkin input.
Exact Duhamel tested independently by integrating triangular primitives."""
import json
import numpy as np
from check_layer_momentum_return import model

def run():
    # Use the full eigenvectors only in this bounded diagnostic; check every
    # propagator primitive at t=0 and its large-time limit against direct solves.
    T,p,d,b=model(3,.25,94);k=(p[:,[0,2]].sum(1)>0)
    W=np.where(((d==6)&k)[:,None]&(d==4)[None,:],T,0)
    E=W-W.T;S=T-E;h=(-1.)**p.sum(1)
    def decomp(A):
        w,V=np.linalg.eig(A);c=np.linalg.solve(V,b)
        err=np.linalg.norm(V@(w*c)-A@b)
        assert err<1e-8
        def prime(t):
            result=V@(c*(-np.expm1(-t*w))/w)
            assert np.linalg.norm(result.imag)<1e-8
            return result.real
        def tri(t):
            return float((b@V@(c*(1+np.expm1(-t*w)/(t*w))/w)).real)
        assert min(w.real)>0 and np.linalg.norm(prime(10000)-np.linalg.solve(A,b))<1e-8
        return prime,tri
    pT,tT=decomp(T);pS,tS=decomp(S)
    z,weights=np.polynomial.legendre.leggauss(64);rows=[]
    for t in (.5,2.,8.,32.):
        x=tT(t)-tS(t);via=-sum(w*(h*pT(t*(1-a)/2))@E@pS(t*(1+a)/2)/2 for a,w in zip(z,weights))
        assert abs(x-via)<1e-9
        rows.append(dict(time=t,direct=float(x),via=float(via)))
    return rows
if __name__=='__main__':print(json.dumps(run(),indent=2))
