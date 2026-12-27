"""R115. Entire second coefficient for two switched exponential waits, true initial Gibbs.
One-column boards allow exact polynomial propagation for two insertions and an
independent transfer-quadrature read of each raw monomial through degree six.
"""
import itertools,json,functools
import numpy as np
from check_zero_width import gibbs_matrix

def board(N,order):
    n=N-1; eps=.2; dim=2*N
    K,_,S,_,_,_,_,_,mat=gibbs_matrix(order,N,eps)
    c=np.diag(np.linalg.inv(K))
    for _ in range(100):
        H=K+3*eps*np.diag(c);c=np.diag(np.linalg.inv(H))
    ref=np.block([[np.linalg.inv(H),0*K],[0*K,np.eye(N)]])
    actual=np.block([[S,0*K],[0*K,np.eye(N)]])
    delta=actual-ref
    idx=[s for j in (0,2,4,6) for s in itertools.combinations_with_replacement(range(dim),j)]
    num={z:i for i,z in enumerate(idx)};L=len(idx)
    T=np.zeros((L,L));V=0*T;v=np.zeros(L)
    def add(A,col,x,z):
        A[num[tuple(sorted(z))],col]+=x
    for col,z in enumerate(idx):
        for t,h in enumerate(z):
            r=z[:t]+z[t+1:]
            if h<N:
                add(T,col,-1,r+(h+N,));continue
            i=h-N
            for j in range(N):add(T,col,H[i,j],r+(j,))
            if i in (0,n):
                add(T,col,1,z)
                if h in r:
                    p=r.index(h);add(T,col,-r.count(h),r[:p]+r[p+1:])
            if len(z)<=4:
                add(V,col,-3*eps*c[i],r+(i,))
                add(V,col,eps,r+(i,i,i))
    for a in range(n):
        for p in (a+N,a+N+1):
            for h,sign in [(a,1),(a+1,-1)]:
                v[num[tuple(sorted((p,h)))]]+=sign*np.sqrt(n)/(2*n)
    # Independently integrate original non-Gaussian monomials against the heat.
    u=[(-np.sqrt(n)/2,(N,N)),(np.sqrt(n)/2,(2*N-1,2*N-1))]
    raw=mat([u],[[(1.,z)] for z in idx])[0]
    @functools.lru_cache(None)
    def moment(z):return mat([[(1.,())]],[[(1.,z)]])[0,0]
    split=np.zeros((4,L))
    for col,z in enumerate(idx):
        for j in range(len(z)):
            for k in range(j):
                i=z[j]
                if i!=z[k] or i not in (N,2*N-1):continue
                wt=(-1 if i==N else 1)*np.sqrt(n)
                r=[v for t,v in enumerate(z) if t not in (k,j)]
                vv=np.zeros(4)
                if len(r)==0:vv[0]=1.
                elif len(r)==2:
                    a,b=r;vv[:2]=[ref[a,b],delta[a,b]]
                else:
                    for h in (1,2,3):
                        a,b=r[0],r[h];c0,f=[r[t] for t in (1,2,3) if t!=h]
                        vv[0]+=ref[a,b]*ref[c0,f]
                        vv[1]+=delta[a,b]*ref[c0,f]+ref[a,b]*delta[c0,f]
                        vv[2]+=delta[a,b]*delta[c0,f]
                    vv[3]=moment(tuple(r))-vv[:3].sum()
                split[:,col]+=wt*vv
    err=float(np.max(abs(split.sum(0)-raw)));assert err<2.e-10,err
    signs=np.array([(-1.)**sum(j>=N for j in z) for z in idx])
    rows=[]
    for rate in (.5,2.):
        alpha=rate/n
        Rp=alpha*np.linalg.solve(T+alpha*np.eye(L),np.eye(L))
        Rs=[Rp,signs[:,None]*Rp*signs]
        coeff=[]
        for ds in [(0,1),(1,0)]:
            # Taylor coefficient extraction for (alpha+T+lambda V)^-1.
            y=[v,np.zeros_like(v),np.zeros_like(v)]
            for d in reversed(ds):
                R=Rs[d];Vd=V if d==0 else -V
                u0=R@y[0];u1=R@(y[1]-(Vd@u0)/alpha)
                u2=R@(y[2]-(Vd@u1)/alpha)
                y=[u0,u1,u2]
            exact=float(raw@y[2]);parts=split@y[2]
            err=max(err,float(abs(exact-sum(parts))));coeff.append(exact)
            rows.append(dict(rate_times_n=rate,directions=[1-2*d for d in ds],
                             true=exact,gaussian_harmonic=float(parts[0]),
                             one_covariance_difference=float(parts[1]),
                             two_covariance_differences=float(parts[2]),
                             true_fourth_cumulant=float(parts[3])))
        err=max(err,abs(sum(coeff)))
    assert err<2.e-10,err
    return dict(N=N,M=1,order=order,epsilon=eps,max_error=err,rows=rows)
if __name__=='__main__':
    print(json.dumps([board(2,80),board(3,80),board(3,104)],indent=2))
