"""Finite polynomial test of the physical/orthogonal DC covariance matrix."""
import json,numpy as np
from check_section_resistance import board

def run(n,eps,order):
    def ext(q,p,en,ends,add,mul,pair,T):
        N=n+1;I=list(range(1,n-1));K=np.eye(N)+np.diff(np.eye(N),axis=0).T@np.diff(np.eye(N),axis=0)
        q3=[mul(v,mul(v,v)) for v in q]
        F=[add(*zip(q,r),(v,eps)) for r,v in zip(K,q3)]
        def bond(x,y,i):return add((mul(x[i+1],y[i]),1),(mul(x[i],y[i+1]),-1))
        def lin(v,c):return add(*zip(v,c))
        J=[add((mul(add((p[i],1),(p[i+1],1)),add((q[i],1),(q[i+1],-1))),.5)) for i in I]
        rot=[bond(p,q,i) for i in I];raw=lin([bond(p,q3,i) for i in I],np.ones(len(I)))
        w=np.linalg.solve([[pair(j,r) for r in rot] for j in J],[pair(j,raw) for j in J])
        phi=add((lin([bond(F,q3,i) for i in I],np.ones(len(I))),eps/2),(lin([bond(F,q,i) for i in I],w),-eps/2))
        def check(A,c,h,k,o,a):
            P=lambda X:np.linalg.pinv(X,rcond=1e-12)
            u,b,psi,e=c[:,h:h+4].T
            f=c[:,o];V=np.array([f,b,psi]).T
            full=P(A);r=P(A[h:,h:]);comp=P(A[h+1:,h+1:])
            dc=.5-b@full@b;ux=u[h:];er=e[h:];g=ux@r@ux
            N=V.T@full@V;M=V[h+1:].T@comp@V[h+1:]
            w0=V[h:].T@er-V.T@full@b
            bad=max(abs(g-dc),np.max(abs(M-N-np.outer(w0,w0)/g)))
            rows=[]
            for z in [.002,.02,.09]:
                x=np.linalg.inv(A[h:,h:]+z*np.eye(len(r)));g1=ux@x@ux
                k1=V[h:].T@x@ux;Z=np.linalg.inv(A[h+1:,h+1:]+z*np.eye(len(comp)))
                M1=V[h+1:].T@Z@V[h+1:];N1=V[h:].T@x@V[h:]
                bad=max(bad,np.max(abs(M1-N1-np.outer(k1,k1)/g1)))
                rows.append(dict(z=z,g=g1,angular=k1[0],physical_after_storage=N1[0,0],compressed=M1[0,0]))
            assert bad<1e-6,(n,bad)
            return dict(n=n,eps=eps,order=order,dc=dc,k=w0.tolist(),labels=['position','bath','current_force'],
                full=N.tolist(),resistance=M.tolist(),max_error=bad,positive=rows)
        return [phi],check
    return board(n,eps,order,extension=ext,whole_extension=True)
if __name__=='__main__':print(json.dumps([run(6,.2,96),run(6,.2,128),run(8,.35,144)],indent=2))
