"""R120: exact polynomial generator, one-column Gibbs transfer quadrature.
Finite Galerkin check only. The two cut sources are constructed from bonds."""
import json
import numpy as np
from check_force_rotations import run

def board(n,eps,order):
    N=n+1
    def make(q,p,one,odd,mul,add,unit,pair,T):
        def sumw(terms):return add(*terms)
        def bil(U):return sumw([(mul(p[i],q[j]),U[i,j]) for i,j in zip(*np.nonzero(U))])
        K=np.eye(N)+np.diff(np.eye(N),axis=0).T@np.diff(np.eye(N),axis=0)
        q2=[mul(v,v) for v in q];p2=[mul(v,v) for v in p]
        F=[];ang=[];omlist=[]
        for i in range(2,n-1):
            for j in range(i+1,n-1):
                if (i,j)>(n-j,n-i):continue
                U=np.zeros((N,N));U[i,j]=1;U[j,i]=-1;U=U-U[::-1,::-1]
                omlist.append(U);ang.append(bil((U@K+K@U)/2))
                F.append(add((bil(U@K),1),*[(mul(p[k],mul(q2[l],q[l])),eps*U[k,l]) for k,l in zip(*np.nonzero(U))]))
        G=list(map(T,F))
        b=add((p2[0],.5),(p2[-1],-.5))
        ee=[add((p2[i],.5),(q2[i],.5),(mul(q2[i],q2[i]),eps/4)) for i in range(N)]
        flux=[]
        for i in range(n):
            dq=add((q[i+1],1),(q[i],-1));cost=mul(dq,dq)
            for k in (i,i+1):ee[k]=add((ee[k],1),(cost,.25))
            flux.append(add((mul(dq,add((p[i],1),(p[i+1],1))),-.5)))
        cuts=[2,n-3];energy=[];J=[flux[i] for i in cuts]
        for c in cuts:
            e=sumw([(v,.5 if i<=c else -.5) for i,v in enumerate(ee)])
            energy.append(add((e,1),(one,-pair(e,one))))
        pols=F+G+[b]+energy+J+ang+[T(v) for v in G]+[bil(U@K) for U in omlist]
        pols += [mul(q[i],q[j]) for i in range(N) for j in range(i,N)]
        pols += [mul(p[i],p[j]) for i in range(N) for j in range(i,N)]
        pols += [mul(p[i],q[j]) for i in range(N) for j in range(N)]
        Gm=np.array([[pair(u,v) for v in pols] for u in pols])
        TV=list(map(T,pols))
        A0=np.array([[pair(u,v) for v in TV] for u in pols])
        # Remove exact polynomial dependencies in a Euclidean Gram embedding
        # before orthogonalizing. Tiny negative roundoff eigenvalues are null.
        lam,O=np.linalg.eigh((Gm+Gm.T)/2);keep=lam>1e-12*lam[-1]
        assert lam[0]>-1e-12*lam[-1]
        X=np.sqrt(lam[keep])[:,None]*O[:,keep].T
        Qg=[]
        for v0 in X.T:
            v=v0.copy()
            if Qg:
                basis=np.array(Qg).T
                for _ in range(2):v-=basis@(basis.T@v)
            if np.linalg.norm(v)>1e-8*max(1,np.linalg.norm(v0)):Qg.append(v/np.linalg.norm(v))
        assert len(Qg)==sum(keep)
        Q=(O[:,keep]/np.sqrt(lam[keep]))@np.array(Qg).T
        A=Q.T@A0@Q
        k=len(F);r=2*k;dim=len(A);coef=Q.T@Gm
        b=coef[:,r];e=coef[:,r+1:r+3];j=coef[:,r+3:r+5]
        lmap=np.linalg.solve(coef[:k,:k].T,coef[:,r+5:r+5+k].T)
        W=np.linalg.inv(A[k:r,:k].T);C=A[r:,k:r]@W;M=W.T@W
        d=j[:k];jr=j[r:];eR=e[r:];T0=A[r:,r:]
        norm=np.linalg.norm
        err=max(norm(A@e-b[:,None]-j),norm(e[k:r]+W@d),norm(T0@eR-b[r:,None]-jr-C@d),
                norm(Q.T@Gm@Q-np.eye(dim)),norm(coef[:k,:k].T@d+
                  np.array([[U[c,c+1] for c in cuts] for U in omlist])))
        diagnostics={"storage":norm(A@e-b[:,None]-j),"contact":norm(e[k:r]+W@d),"rest":norm(T0@eR-b[r:,None]-jr-C@d),"orthogonal":norm(Q.T@Gm@Q-np.eye(dim)),"static":norm(coef[:k,:k].T@d+np.array([[U[c,c+1] for c in cuts] for U in omlist]))}
        rows=[]
        for z in (.003,.03,.12):
            D=np.eye(k)+z*z*M
            eig,O=np.linalg.eigh(D);dh=(O*np.sqrt(eig))@O.T
            ch=np.linalg.solve(dh,C.T).T
            R0=np.linalg.inv(T0+z*np.eye(dim-r));S=ch.T@R0@ch
            val,U=np.linalg.eigh(np.eye(k)+z*(S+S.T)/2)
            amp=np.sqrt(z)*(U*np.sqrt(val))@U.T@dh
            x=np.linalg.solve(A+z*np.eye(dim),np.column_stack([b,j]))
            mass=norm(amp@x[:k,0])**2
            face=b@x[:,0];bare=b[r:]@R0@b[r:]
            js=jr+C@np.linalg.solve(D,d)
            rr=np.linalg.inv(T0+z*np.eye(dim-r)+z*ch@ch.T)
            cut=js.T@rr@js+z*d.T@M@np.linalg.solve(D,d)
            gamma=dh@(np.eye(k)+z*S)@dh
            loop=z*np.linalg.solve(A+z*np.eye(dim),np.eye(dim,k))[:k]
            reciprocal=norm(np.linalg.inv(gamma)+loop-np.eye(k))
            diagnostics[str(z)]=[abs(face-bare-mass),norm(cut-j.T@x[:,1:]),norm(S-S.T),reciprocal]
            err=max(err,*diagnostics[str(z)])
            storage=norm(amp@(x[:k,1:]+x[:k,[0]]),axis=0)
            allowance=2*np.sqrt(z)*norm(e,axis=0)
            assert np.all(storage<=allowance+1e-7)
            angular=amp@(lmap@x)
            rows.append(dict(z=z,face_increment=mass,angular_face=norm(angular[:,0])**2,
                angular_cut_cross=float(angular[:,1]@angular[:,2]),
                amplified_storage=storage.tolist(),storage_bound=allowance.tolist(),
                quadratic_readout_error=norm(amp@x[:k]-angular,axis=0).tolist(),
                maximum_feedback=float(val.max()-1),original_rotation_resolvent=float(np.linalg.norm(loop,2)),feedback_reciprocal_error=float(reciprocal)))
        assert err<5e-7,(err,diagnostics)
        return dict(n=n,M=1,epsilon=eps,order=order,cuts=cuts,dimension=dim,rotations=k,max_error=err,rows=rows)
    return run(n,eps,order,make)
if __name__=='__main__':print(json.dumps([board(6,.2,96),board(6,.2,128),board(8,.35,144)],indent=2))
