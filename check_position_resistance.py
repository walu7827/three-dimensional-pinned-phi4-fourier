"""A true one-column transfer quadrature and finite polynomial Galerkin check."""
import json,numpy as np
from check_section_resistance import board

def run(n,eps,order,shift=False):
    def ext(q,p,en,ends,add,mul,pair,T):
        N=n+1;I=list(range(1,n-1));K=np.eye(N)+np.diff(np.eye(N),axis=0).T@np.diff(np.eye(N),axis=0)
        q2=[mul(v,v) for v in q];q3=[mul(x,y) for x,y in zip(q,q2)]
        def lin(v,c):return add(*zip(v,c))
        F=[add((lin(q,r),1),(x,eps)) for r,x in zip(K,q3)]
        def skew(left,right,i,j):return add((mul(left[i],right[j]),1),(mul(left[j],right[i]),-1))
        Js=[add((mul(add((p[i],1),(p[i+1],1)),add((q[i],1),(q[i+1],-1))),.5)) for i in I]
        rs=[skew(p,q,i+1,i) for i in I]
        arr=[(i+1,i,1.) for i in I]
        if shift:arr=[(i+2,i,.5) for i in I[:-1]]+[(2,1,-.4),(n-1,n-2,-.4)]
        def V(x,y):return add(*[(skew(x,y,i,j),b) for i,j,b in arr])
        mat=np.array([[pair(j,r) for r in rs] for j in Js]);raw=V(p,q3)
        w=np.linalg.solve(mat,[pair(j,raw) for j in Js])
        Y=add((raw,eps/2),(lin(rs,w),-eps/2))
        phi=add((V(F,q3),eps/2),(lin([skew(F,q,i+1,i) for i in I],w),-eps/2))
        B=add(*[(mul(mul(p[i],p[j]),add((q2[j],1),(q2[i],-1))),1.5*eps*b) for i,j,b in arr])
        err=max([abs(x) for x in add((T(Y),1),(phi,-1),(B,1)).values()]+[0.])
        err=max(err,max(abs(pair(Y,j)) for j in Js),max(abs(pair(phi,v)) for v in en[2:n-1]))
        ratio=np.max((np.sum(abs(mat),axis=1)-np.diag(mat))/np.diag(mat))
        def check(A,extra,b,psi,e):
            y,ph,bk=extra.T;rows=[]
            d=ph-bk;bad=max(err,np.linalg.norm(A@y-d))
            for z in [0,.0001,.01,.05]:
                if z:R=np.linalg.inv(A+z*np.eye(len(A)))
                else:R=np.linalg.pinv(A,rcond=1e-12)
                def M(v):return v@R@v
                u,v,h=M(bk),M(ph),M(d)
                # The difference has zero dissipative energy when z vanishes.
                bad=max(bad,h-4*z*(y@y),abs(u-v) if not z else 0)
                rows.append(dict(z=z,velocity=u,position=v,difference=h))
            assert bad<1e-7,(n,bad)
            return dict(n=n,eps=eps,order=order,shift=shift,weights=w.tolist(),
                        diagonal_dominance_ratio=ratio,max_error=bad,rows=rows)
        return [Y,phi,B],check
    return board(n,eps,order,extension=ext)
if __name__=='__main__':print(json.dumps([run(6,.2,96),run(6,.2,128),run(8,.35,144,True)],indent=2))
