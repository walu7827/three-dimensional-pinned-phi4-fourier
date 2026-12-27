"""R116. Actual one-column Gibbs polynomial Gram, independent leading coefficients,
matched quadratic generator, positive widths and full Schur equations."""
import functools,json
import numpy as np
from check_zero_width import gibbs_matrix

def run(N,order):
    eps=.2;n=N-1;_,_,S,basis,k,g,T,op,mat=gibbs_matrix(order,N,eps);b=len(T);eye=np.eye(b)
    cov=np.block([[S,0*S],[0*S,np.eye(N)]])
    @functools.lru_cache(None)
    def wick(r):
        if not r:return 1.
        return sum(cov[r[0],r[j]]*wick(r[1:j]+r[j+1:]) for j in range(1,len(r)))
    def hmat(a,b):
        return np.array([[sum(c*d*wick(tuple(sorted(z+y))) for c,z in p for d,y in q) for q in b] for p in a])
    gh=hmat(basis,basis)
    def orth(g):
        w=eye.copy();w[:k,k:]=-np.linalg.solve(g[:k,:k],g[:k,k:]);return w
    og=orth(gh);om=orth(g)
    h=og.T@gh@og;h[:k,k:]=0;h[k:,:k]=0
    v=np.linalg.inv(np.linalg.cholesky(h)).T
    inc=om@v;true=inc.T@g@inc
    fac=eye.copy();fac[k:,k:]=np.linalg.inv(true[k:,k:]);W=inc@fac
    mass=W.T@g@W;K=n*W.T@T@W;theta=np.diag([(-1.)**sum(i>=N for i in p[0][1]) for p in basis])
    B=np.sqrt(n)*W.T@mat(basis,[[(.5,(N,N)),(-.5,(2*N-1,2*N-1))]])[:,0]
    bare=n*W[:k,:k].T@hmat(basis[:k],[op(p,False) for p in basis[:k]])@W[:k,:k]
    higher=np.zeros((b-k,k));key={tuple(row[0][1]):j for j,row in enumerate(basis[k:])}
    for col,row in enumerate(basis[:k]):
        for f,inds in op(row,True):
            z=tuple(sorted(inds))
            if z in key:higher[key[z],col]+=f
    vertex=n*np.linalg.solve(v[k:,k:],higher@v[:k,:k])
    err=max(np.max(abs(K[:k,:k]-bare)),np.max(abs(K[k:,:k]-vertex)),np.max(abs(K[:k,k:]+vertex.T)),
            np.max(abs(K.T-theta@K@theta)),np.max(abs(mass@B-B)),np.max(abs(B[k:])))
    oldB=np.sqrt(n)*mat(basis,[[(.5,(N,N)),(-.5,(2*N-1,2*N-1))]])[:,0]
    dc=float(B@np.linalg.solve(K,B));err=max(err,abs(dc-oldB@np.linalg.solve(n*T,oldB)))
    rows=[]
    for s in (.0001,.01,.1):
        x=np.linalg.solve(K+s*eye,B);z=np.linalg.solve(K+s*mass,B)
        change=abs(B@(x-z));bound=s*np.linalg.norm(mass-eye,2)*np.linalg.norm(x)*np.linalg.norm(z)
        assert change<=bound+1e-12
        err=max(err,abs(B@z-oldB@np.linalg.solve(n*T+s*g,oldB)))
        for r in (.007,.7):
            a=K+s*eye-1j*r*theta;full=np.linalg.inv(a);R=np.linalg.inv(a[:k,:k])
            F=a[k:,k:]+vertex@R@vertex.T
            y=R@(-B[:k]);force=vertex@y;rest=full[:,k:]@force
            err=max(err,np.max(abs(np.linalg.inv(F)-full[k:,k:])),
                    np.max(abs(np.r_[y,np.zeros(b-k)]+full@B-rest)))
        rows.append(dict(s=s,heat_width_change=float(change),bound=float(bound)))
    assert err<5e-9,err
    return dict(N=N,M=1,order=order,epsilon=eps,quadratic=k,fourth=b-k,dc_pairing=dc,
                changed_mass_norm=float(np.linalg.norm(mass-eye,2)),rows=rows,max_error=float(err))
if __name__=='__main__':
    print(json.dumps([run(3,80),run(3,96),run(4,128)],indent=2))
