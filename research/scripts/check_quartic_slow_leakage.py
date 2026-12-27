"""R119. Full degree-four slow modes on one-column Gibbs boards; measure the
true sixth output without replacing the original quartic force by a Gaussian."""
import json,itertools
import numpy as np
from check_force_rotations import run
def plate(n,e,order):
    def measure(q,p,one,odd,mult,plus,unit,pair,T):
        N=n+1;bs=[];types=[];k=0
        for d in (2,4):
            for s in itertools.combinations_with_replacement(range(2*N),d):
                mir=tuple(sorted((x//N+1)*N-1-x%N for x in s))
                if s>=mir:continue
                bs.append(odd({sum(unit[x] for x in s):1.}));types.append(sum(x>=N for x in s))
            if d==2:k=len(bs)
        gram=lambda a,b:np.array([[pair(x,y) for y in b] for x in a])
        G=gram(bs,bs);A0=list(map(T,bs));W=np.linalg.inv(np.linalg.cholesky(G)).T
        A=W.T@gram(bs,A0)@W
        # Subtract the projected polynomial itself before taking two moments.
        U=[plus((f,1),*[(bb,-a) for a,bb in zip(np.linalg.solve(G,gram(bs,[f]))[:,0],bs)]) for f in A0]
        # Tiny coefficient round-off on exact lower-degree terms may be dropped
        # only in this numeric diagnostic; it is also tested by its incoming norm.
        U=[{i:c for i,c in f.items() if abs(c)>2e-9} for f in U]
        U2=W.T@gram(U,U)@W;U2=(U2+U2.T)/2
        def span(cols):
            if not len(cols):return np.zeros((len(A),0))
            x=W.T@gram(bs,cols);x[:k]=0
            u,s,_=np.linalg.svd(x,full_matrices=False)
            return u[:,s>1.e-8]
        pure=span([b for t,b in zip(types[k:],bs[k:]) if t==0])
        rot=[]
        for i,j in itertools.combinations(range(N),2):
            rot.append(odd(plus((mult(p[i],mult(q[j],mult(q[j],q[j]))),1),(mult(p[j],mult(q[i],mult(q[i],q[i]))),-1))))
        rr=span(rot)
        zero=len(A)-k-pure.shape[1]-rr.shape[1]
        spec=np.linalg.eigvalsh(U2[k:,k:]);assert sum(spec>1e-7)==zero
        leak_dark=np.linalg.norm(U2@np.column_stack((pure,rr)))
        H=A.T@A+U2/e**2;iv=np.linalg.inv(np.linalg.cholesky(H))
        momentum=np.eye(len(A));momentum[:k,:k]=0;momentum-=pure@pure.T
        best=float(max(np.linalg.eigvalsh(iv@momentum@iv.T))**.5)
        th=np.diag([(-1.)**t for t in types]);s=1e-5;J=(n*A+s*np.eye(len(A)))@th
        t,Y=np.linalg.eigh((J+J.T)/2);y=th@Y[:,np.argmin(abs(t))]
        return dict(n=n,M=1,epsilon=e,order=order,quartic_dimension=len(A)-k,
                 position=pure.shape[1],skew=rr.shape[1],visible=zero,leak_dark=float(leak_dark),
                 least_visible=float(min(spec[spec>1e-7])**.5/e),
                 joint_optimal_constant=best,slow_abs_eigen=float(min(abs(t))),
                 slow_fourth_momentum=float(max(0,y@momentum@y)**.5),
                 slow_sixth_over_n_eps=float(max(0,y@U2@y)**.5/e))
    return run(n,e,order,measure)
if __name__=='__main__':print(json.dumps([plate(1,.2,112),plate(2,.2,112),plate(3,.35,128)],indent=2))
