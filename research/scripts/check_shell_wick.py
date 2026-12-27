"""Conditional Gaussian contraction with an actual one-column Gibbs source.
Check all-time cancellation with a Lyapunov solve independent of phase pairing."""
import json,numpy as np
from check_force_rotations import run

def case(n,eps,order):
    def calc(q,p,one,odd,mul,add,unit,pair,T):
        N=n+1;I=np.arange(1,n-1);K=np.eye(N)+np.diff(np.eye(N),axis=0).T@np.diff(np.eye(N),axis=0)
        lin=lambda x,a:add(*zip(x,a))
        q3=[mul(x,mul(x,x)) for x in q];F=[add((lin(q,r),1),(s,eps)) for r,s in zip(K,q3)]
        def bond(x,y,i):return add((mul(x[i+1],y[i]),1),(mul(x[i],y[i+1]),-1))
        js=[add((mul(add((p[i],1),(p[i+1],1)),add((q[i],1),(q[i+1],-1))),.5)) for i in I]
        ro=[bond(p,q,i) for i in I];r=lin([bond(p,q3,i) for i in I],np.ones(len(I)))
        w=np.linalg.solve([[pair(j,s) for s in ro] for j in js],[pair(j,r) for j in js])
        f=add((lin([bond(F,q3,i) for i in I],np.ones(len(I))),eps/2),(lin([bond(F,q,i) for i in I],w),-eps/2))
        S=np.array([[pair(x,y) for y in q] for x in q]);J=K.copy()
        for it in range(160):
            C=np.linalg.inv(J);J=K+3*eps*np.diag(np.diag(C))
        C=np.linalg.inv(J);D=np.zeros_like(K);D[0,0]=D[-1,-1]=1
        A=np.block([[0*K,np.eye(N)],[-J,-D]])
        pf=lambda i:np.eye(2*N)[N+i]
        val,vec=np.linalg.eig(A);iv=np.linalg.inv(vec);E=lambda t:((vec*np.exp(t*val))@iv).real
        bad=abs(pair(one,f));tot=np.zeros(4)
        for t,s,a,i in [(2.5,.8,0,2),(1.5,1.3,n,1),(3.7,1.8,n,2)]:
            u=t-s;x=E(s)[i,:N];y=E(t)[N+a,:N];xp=lin(q,x);yp=lin(q,y)
            xx=mul(xp,xp);xy=mul(xp,yp);vx=x@C@x;vxy=x@C@y
            ux=C[i,i]-vx;cYX=E(u)[N+a,:N]@C[:,i];uy=cYX-vxy
            # Integrate over all harmonic momenta and future noises conditional on q(0).
            raw=add((mul(xx,xy),1),(xy,3*(ux-C[i,i])),(xx,3*uy),(one,3*uy*(ux-C[i,i])))
            m2xx=pair(f,xx);m2xy=pair(f,xy);cm=pair(f,mul(xx,xy))-3*m2xy*(x@S@x)-3*m2xx*(y@S@x)
            defect=3*m2xy*(x@(S-C)@x)+3*m2xx*(y@(S-C)@x)
            lower=3*cYX*m2xx
            bad=max(bad,abs(pair(f,raw)-cm-defect-lower),abs(cYX+E(u)[i,N+a]))
            tot+=abs(np.array([pair(f,raw),cm,defect,lower]))
        ly=[]
        for z in (0.,.005,.07):
            for a,i in [(0,2),(n,1)]:
                C0=np.outer(pf(a),pf(a));Aj=A-z*np.eye(2*N)/2
                eye=np.eye(2*N);L=np.linalg.solve(np.kron(Aj,eye)+np.kron(eye,Aj),-C0.ravel()).reshape(2*N,2*N)
                bad=max(bad,abs(L[N+i,i]-.5*z*L[i,i]))
                ly.append([z,a,i,L[N+i,i],L[i,i]])
        assert bad<1e-10,(n,bad)
        return dict(n=n,eps=eps,order=order,max_error=bad,summed_absolute=['raw','connected','covariance_mismatch','quadratic'],
            values=tot.tolist(),lyapunov=ly)
    return run(n,eps,order,analyze=calc)
if __name__=='__main__':print(json.dumps([case(5,.23,96),case(5,.23,128),case(6,.18,128)],indent=2))
