"""R117. Actual one-column Gibbs moments with matched quadratic and Hartree fourth
coefficient norms. Finite Galerkin tests; omitted sixth degree is not modeled.
"""
import json,functools
import numpy as np
from check_zero_width import gibbs_matrix
from check_first_covariance import expm

def run(N,order):
    n=N-1;eps=.2;K,Hstar,S,bs,k,g,T,op,mat=gibbs_matrix(order,N,eps)
    I=np.eye(N);c=np.diag(np.linalg.inv(K));b=len(bs);eye=np.eye(b)
    for _ in range(120):
        H=K+np.diag(3*eps*c);c=np.diag(np.linalg.inv(H))
    def metric(S):
        cov=np.block([[S,0*S],[0*S,I]])
        @functools.lru_cache(None)
        def wick(z):
            if not z:return 1.
            return sum(cov[z[0],z[j]]*wick(z[1:j]+z[j+1:]) for j in range(1,len(z)))
        return np.array([[sum(c*d*wick(tuple(sorted(x+y))) for c,x in p for d,y in q)
                          for q in bs] for p in bs])
    gm=metric(S);gh=metric(np.linalg.inv(H))
    def orth(f):
        w=eye.copy();w[:k,k:]=-np.linalg.solve(f[:k,:k],f[:k,k:]);return w
    oh=orth(gh);v=eye.copy()
    v[:k,:k]=np.linalg.inv(np.linalg.cholesky(gm[:k,:k])).T
    v[k:,k:]=np.linalg.inv(np.linalg.cholesky((oh.T@gh@oh)[k:,k:])).T
    inc=orth(g)@v;G=inc.T@g@inc;fac=eye.copy();fac[k:,k:]=np.linalg.inv(G[k:,k:])
    W=inc@fac;A=n*W.T@T@W
    lookup={p[0][1]:j for j,p in enumerate(bs[k:])}
    def highest(row,deg):
        out=np.zeros(b-k)
        for fac,ix in row:
            for a,i in enumerate(ix):
                rem=ix[:a]+ix[a+1:]
                if i<N:terms=[(-fac,rem+(i+N,))] if deg==4 else []
                elif deg==2:terms=[(fac*eps,rem+(i-N,)*3)]
                else:
                    terms=[(fac*H[i-N,j],rem+(j,)) for j in np.flatnonzero(H[i-N])]
                    if i-N in (0,n):terms.append((fac,ix))
                for v0,z in terms:
                    lab=tuple(sorted(z))
                    if lab in lookup:out[lookup[lab]]+=v0
        return out
    V=n*np.linalg.solve(v[k:,k:],np.stack([highest(p,2) for p in bs[:k]],axis=1)@v[:k,:k])
    K4=n*np.linalg.solve(v[k:,k:],np.stack([highest(p,4) for p in bs[k:]],axis=1)@v[k:,k:])
    # Matched harmonic low generator from the separate measure and drift.
    lowpol={p[0][1]:j for j,p in enumerate(bs[:k])};a=np.zeros((k,k))
    for col,p in enumerate(bs[:k]):
        for f,z in op(p,False):
            key=tuple(sorted(z))
            if key in lowpol:a[lowpol[key],col]+=f
    A2=n*np.linalg.solve(v[:k,:k],a@v[:k,:k])
    comp=np.block([[A2,-V.T],[V,K4]])
    u=np.sqrt(n)/2*W.T@mat(bs,[[(1.,(N,N)),(-1.,(2*N-1,2*N-1))]])[:,0]
    theta=np.diag([(-1.)**sum(i>=N for i in p[0][1]) for p in bs])
    s=.001;err=max(np.linalg.norm((A-comp)[:k,:]),np.linalg.norm((A-comp)[:,:k]),
                  np.linalg.norm(comp.T-theta@comp@theta),np.linalg.norm(u[k:]))
    assert np.linalg.eigvalsh((comp+comp.T)/2)[0]>-2e-10
    E4=np.eye(b-k);R=np.linalg.inv(E4+K4)
    nd,w=np.polynomial.legendre.leggauss(16)
    D=sum(wi*expm(-(.375+.125*xi)*(E4+K4)) for xi,wi in zip(nd,w))/2
    E=sum(wi*t*(wj/4)*expm(-t*(1+xj)/2*(E4+K4)) for xi,wi in zip(nd,w)
          for t in [.375+.125*xi] for xj,wj in zip(nd,w))
    err=max(err,np.linalg.norm(V.T@(R-E-D@E-D@R@D)@V))
    rows=[]
    for r in (1.e-6,.007,.1):
        full=A+s*eye-1j*r*theta
        y=np.linalg.solve(full[:k,:k],-u[:k]);f=np.r_[np.zeros(k),V@y]
        z=np.linalg.solve(full,f);one=np.linalg.solve(eye+comp,f)
        for lam in (1.,.25,.04):
            h=np.linalg.solve(lam*eye+comp,f)
            gstop=(lam-s)*h+1j*r*theta@h-(A-comp)@h
            check=max(np.linalg.norm(z-h-np.linalg.solve(full,gstop)),
                      np.linalg.norm(h-one-(1-lam)*np.linalg.solve(lam*eye+comp,one)))
            err=max(err,check)
            rows.append(dict(r=r,stop_width=lam,trial_norm=float(np.linalg.norm(h)),
                             residual44_norm=float(np.linalg.norm(((A-comp)@h)[k:])),
                             identity_error=float(check)))
    assert err<2e-8,err
    return dict(n=n,M=1,epsilon=eps,order=order,quadratic=k,fourth=b-k,
                dc_pairing_2_plus_4=float(u@np.linalg.solve(A,u)),
                RV_norm=float(np.linalg.norm(R@V,2)),VRV_norm=float(np.linalg.norm(V.T@R@V,2)),
                max_error=float(err),rows=rows)
if __name__=='__main__':print(json.dumps([run(3,80),run(3,96),run(4,128)],indent=2))
