"""R114. Actual finite-path Gibbs Galerkin and untruncated harmonic quadratic checks."""
import json,numpy as np
from check_zero_width import gibbs_matrix
from check_section_response import layer
from check_interior_heat import reference

def gauss_board(n,m,rate):
    K,H,c,A,_,_=reference(n,m,n**-.5);V=len(K);D=m*m;I=np.eye(2*V)
    th=np.r_[np.ones(V),-np.ones(V)];sig=np.r_[np.ones(D),np.zeros((n-1)*D),-np.ones(D)]
    G=0*I
    indices=range(max(1,n//4),n-max(1,n//4))
    for i in indices:
        for x in range(D):
            a=i*D+x;b=a+D
            for j in [V+a,V+b]:
                for k,sg in [(a,1),(b,-1)]:G[j,k]+=sg*np.sqrt(n)/(4*m*len(indices));G[k,j]=G[j,k]
    def res(S,rev,forward_cov=False):
        T=((th[:,None]*A)*th if rev else A)-rate/(2*n)*I
        if forward_cov:T=T.T
        U=np.linalg.inv(I-T/8);R=2*U-I;C=U.T@S@U*(rate/n/4)
        for _ in range(80):
            if np.linalg.norm(R,np.inf)<1.e-14:break
            C=C+R.T@C@R;R=R@R
        else:raise ValueError('Cayley tail')
        return (C+C.T)/2
    f=res(res(G,False),True)-res(res(G,True),False)
    exact=float(-np.sqrt(n)/m*(sig*np.diag(f)[V:]).sum())
    # Hartree equilibrium at first force order. Before/after factors at the
    # insertion are independent exponential waits; the charge is a signed covariance.
    Xi=np.diag(np.r_[np.zeros(V),-np.sqrt(n)/m*sig]);cov=np.linalg.inv(H)
    def first(dirs):
        total=0.
        for j,rev in enumerate(dirs):
            X=Xi.copy();Y=G.copy()
            for b in dirs[:j+1]:X=res(X,b,True)
            for b in dirs[j:][::-1]:Y=res(Y,b)
            total-=6*n**-.5*(-1 if rev else 1)*(n/rate)*(np.diag(X)[:V]@np.diag(cov@Y[:V,V:]))
        return total
    return exact,float(first([True,False])-first([False,True]))

def finite(N,order):
    e=.2;n=N-1;_,_,_,basis,k,gram,raw,op,mat=gibbs_matrix(order,N,e);solve=np.linalg.solve
    L=np.linalg.inv(np.linalg.cholesky(gram));K=n*L@raw@L.T;I=np.eye(len(K))
    t=np.array([(-1.)**sum(i>=N for i in z[0][1]) for z in basis]);th=np.diag(t)
    def coord(p):return (L@mat(basis,[p]))[:,0]
    B=np.sqrt(n)*coord([(.5,(N,N)),(-.5,(2*N-1,2*N-1))])
    # Project the physical cut into the spatial mirror-odd sector.
    pos=n//2;fl=[(s*np.sqrt(n)/2,(N+j,h)) for j in [pos,pos+1] for h,s in [(pos,1),(pos+1,-1)]]
    u=-B;v=coord(fl)
    K0=np.eye(N)+np.diff(np.eye(N),axis=0).T@np.diff(np.eye(N),axis=0)
    c=np.diag(np.linalg.inv(K0))
    for _ in range(100):H=K0+np.diag(3*e*c);c=np.diag(np.linalg.inv(H))
    cov=np.linalg.inv(H)
    def act(z):
        r=[]
        for coef,ix in z:
            for j,h in enumerate(ix):
                rest=ix[:j]+ix[j+1:]
                if h<N:r.append((-coef,rest+(h+N,)));continue
                a=h-N
                for b in np.flatnonzero(H[a]):r.append((coef*H[a,b],rest+(b,)))
                if a in (0,n):
                    r.append((coef,ix))
                    if h in rest:r.append((-coef,()))
        return r
    H2=n*L[:k,:k]@mat(basis[:k],[act(b) for b in basis[:k]])@L[:k,:k].T
    def raw_matrix(y):
        rawy=L[:k,:k].T@y;A=np.zeros((2*N,2*N),dtype=y.dtype)
        for c0,terms in zip(rawy,basis[:k]):
            for fac,(i,j) in terms:A[i,j]+=fac*c0/2;A[j,i]+=fac*c0/2
        return A
    def tad(y):
        A=raw_matrix(y);aa=3*e*np.diag(cov@A[:N,:N]@cov)
        return coord([(aa[i],(i,i)) for i in range(N)])[:k]
    S2=np.eye(k)+np.column_stack([tad(vv) for vv in np.eye(k)])
    s=.007;A0=K+s*I;J=A0@th;lam,Q=np.linalg.eigh(J)
    prs=solve(K[:k,:k],B[:k]);p=np.r_[prs,np.zeros(len(B)-k)]
    w=A0@p-B;gx,gw=np.polynomial.legendre.leggauss(48);eta=.6
    act_signed=0.;quartic_part=0.;summed=0.;abs_cross=0.;err=0.;rows=[]
    for r,weight in zip(eta*(1+gx)/2,eta*gw/2):
        inv=Q@np.diag(1/(lam-1j*r))@Q.T
        Z=th@inv;M=th@(2*r*inv.real)@th
        gu=Z@w
        act_signed+=weight*np.vdot(gu,M@gu).real
        abs_cross+=weight*np.vdot(Z@u,Z@v).real
        # Explicit quadratic contraction from Wick multiplication and from the zero qq source.
        yy=[];ys=[]
        for b in (u,v):
            y=solve(H2+s*np.eye(k)-1j*r*th[:k,:k],b[:k]);rawy=L[:k,:k].T@y
            A=np.zeros((2*N,2*N),complex)
            for c0,terms in zip(rawy,basis[:k]):
                for fac,(i,j) in terms:A[i,j]+=fac*c0/2;A[j,i]+=fac*c0/2
            aa=6*n*e*np.diag(cov@A[:N,N:]);bb=-3*e*(s-1j*r)*np.diag(cov@A[:N,:N]@cov)
            f2=coord([(cc,(i,i)) for i,cc in enumerate(aa)])
            y=np.r_[y,np.zeros(len(w)-k)];F=(A0-1j*r*th)@y-b;F4=F-f2;yy.append(Z@F4)
            err=max(err,float(np.max(abs(aa-bb))),float(np.max(abs(Z@b-(y-Z@F4-Z@f2)))))
            y2=solve(S2@H2+s*np.eye(k)-1j*r*th[:k,:k],b[:k]);A=raw_matrix(y2)
            # Direct uncontracted quartic force, then explicitly subtract its Wick quadratic.
            ya=np.r_[y2,np.zeros(len(w)-k)]
            rawforce=(K@ya)-np.r_[H2@y2,np.zeros(len(w)-k)]
            two=6*n*e*np.diag(cov@A[:N,N:])
            four=rawforce-coord([(cc,(i,i)) for i,cc in enumerate(two)])
            err=max(err,float(np.max(abs((A0-1j*r*th)@ya-b-four))))
            ys.append(Z@four)
        quartic_part+=weight*np.vdot(yy[0],M@yy[1]).real
        summed+=weight*np.vdot(ys[0],M@ys[1]).real
    true=float((w@Q)@((Q.T@w)*(1/lam-lam/(lam**2+eta**2))))
    ac=float((u@Q)@((Q.T@v)*np.arctan(eta/abs(lam))/abs(lam)))
    err=max(err,abs(act_signed-true),abs(abs_cross-ac))
    for r in [s,.08,.45]:
        C=r*solve(A0+r*I,I);A=I-2*C;Dl=solve(I+A@A.T,I);Dr=solve(I+A.T@A,I)
        U=Q@np.diag(1/(lam-1j*r))@Q.T
        delta=2*(np.vdot(C@(Dl@u),C@(Dr@v))-np.vdot(C.T@(Dl@u),C.T@(Dr@v)))/r**2
        exact=(u@Q)@((Q.T@v)/(r*r+lam*lam))
        B0=2*(th@(I-C.T)+1j*C.T)
        err=max(err,abs(exact-delta),np.max(abs(r*U-B0@Dl@C)))
        hist=[]
        for m in [1,3,6,12]:
            def fil(K):
                Y=I/2
                for _ in range(m-1):Y=I/2+(I-K)@Y/2
                return Y
            dl=fil(A@A.T);dr=fil(A.T@A)
            est=2*(np.vdot(C@(dl@u),C@(dr@v))-np.vdot(C.T@(dl@u),C.T@(dr@v)))/r**2
            hist.append(float(est))
        rows.append(dict(r=r,exact=float(exact),truncated=hist))
    assert err<1.e-8,err
    return dict(N=N,order=order,eta=eta,s=s,signed_integral=act_signed,harmonic_trial_fourth_readout=quartic_part,summed_quadratic_trial_fourth_readout=summed,
                absolute_cross_integral=ac,max_error=float(err),layers=[1,3,6,12],rows=rows)
if __name__=='__main__':
    print(json.dumps(dict(matrices=[finite(N,o) for N,o in [(3,96),(4,128)]],
        analytic_harmonic=[dict(n=n,M=m,r=r,harmonic_and_equilibrium_first=gauss_board(n,m,r)) for n,m,r in [(4,3,1),(4,3,2),(6,3,1),(6,3,2)]]),indent=2))
