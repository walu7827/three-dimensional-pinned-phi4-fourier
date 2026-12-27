"""One-column original Gibbs transfer quadrature and real-generator Galerkin
check. The resistance force and every section are constructed independently."""
import json
import numpy as np
from check_force_rotations import run

def board(n,eps,order,cubic_channels=True,extension=None,whole_extension=False):
    def calc(q,p,one,odd,mul,add,unit,pair,T):
        N=n+1;indices=list(range(1,n-1));k=len(indices)
        def lin(pol,coeff):return add(*list(zip(pol,coeff)))
        q2=[mul(v,v) for v in q];p2=[mul(v,v) for v in p]
        ee=[add((p2[i],.5),(q2[i],.5),(mul(q2[i],q2[i]),eps/4)) for i in range(N)]
        flux=[]
        for i in range(n):
            dq=add((q[i+1],1),(q[i],-1));cost=mul(dq,dq)
            for j in (i,i+1):ee[j]=add((ee[j],1),(cost,.25))
            flux.append(add((mul(dq,add((p[i],1),(p[i+1],1))),-.5)))
        ee=[add((v,1),(one,-pair(v,one))) for v in ee]
        J=[flux[i] for i in indices];F=ee[2:n-1]
        gram=np.array([[pair(u,v) for v in J] for u in J])
        t=np.linalg.solve(gram,np.ones(k));a=1/t.sum();U=lin(J,t*a)
        K=np.eye(N)+np.diff(np.eye(N),axis=0).T@np.diff(np.eye(N),axis=0)
        force=[add((lin(q,K[i]),1),(mul(q2[i],q[i]),eps)) for i in range(N)]
        accel=lin([add((p2[i+1],.5),(p2[i],-.5),
                (mul(add((q[i+1],1),(q[i],-1)),add((force[i],1),(force[i+1],1))),-.5)) for i in indices],t)
        B=add((p2[0],.5),(p2[-1],-.5))
        ends=lin([ee[0],ee[1],ee[-2],ee[-1]],[.5,.5,-.5,-.5])
        pol=F+list(map(T,F))+[U,B,accel,ends]+J+ee
        pol += [mul(v,w) for v in p for w in q]
        pol += [mul(o[i],o[j]) for o in [q,p] for i in range(N) for j in range(i,N)]
        if cubic_channels:pol += [mul(v,mul(q[j],q2[j])) for v in p for j in range(N)]
        pol += [T(accel)]
        if extension:
            extra,check=extension(q,p,ee,ends,add,mul,pair,T)
            offset=len(pol);pol+=extra
        G=np.array([[pair(u,v) for v in pol] for u in pol]);tv=list(map(T,pol))
        L=np.array([[pair(u,v) for v in tv] for u in pol])
        lam,O=np.linalg.eigh((G+G.T)/2);keep=lam>1e-12*lam[-1]
        assert lam[0]>-1e-12*lam[-1]
        X=np.sqrt(lam[keep])[:,None]*O[:,keep].T;basis=[]
        for v0 in X.T:
            v=v0.copy()
            if basis:
                V=np.array(basis).T
                for _ in range(2):v-=V@(V.T@v)
            if np.linalg.norm(v)>1e-8*max(1,np.linalg.norm(v0)):basis.append(v/np.linalg.norm(v))
        assert len(basis)==sum(keep)
        Q=(O[:,keep]/np.sqrt(lam[keep]))@np.array(basis).T;A=Q.T@L@Q;cols=Q.T@G
        h=2*(k-1);u,b,f,e=cols[:,h:h+4].T;uR=u[h:];bR=b[h:];eR=e[h:];rA=A[h:,h:];fQ=f[h+1:]
        norm=np.linalg.norm
        err=max(norm(cols[h:,h+4:h+4+k]-uR[:,None]),norm(A@u/a-f),
                norm(f[:h+1]),norm(rA@eR-uR-bR),norm(Q.T@G@Q-np.eye(len(A))))
        if extension and whole_extension:return check(A,cols,h,k-1,offset,a)
        if extension:return check(rA[1:,1:],cols[h+1:,offset:],bR[1:],fQ,eR[1:])
        P=lambda A:np.linalg.pinv(A,rcond=1e-13)
        dc=.5-b@P(A)@b
        dc_errors=[norm(A@P(A)@b-b),abs(dc-uR@P(rA)@uR),
                   norm(rA[1:,1:]@P(rA[1:,1:])@fQ-fQ),abs(dc*(fQ@P(rA[1:,1:])@fQ)-1)]
        err=max(err,*dc_errors);rows=[]
        for z in (.002,.02,.1):
            def sv(A,b):return np.linalg.solve(A+z*np.eye(len(A)),b)
            y=sv(rA,bR);me=bR@y;g=uR@sv(rA,uR);m=b@sv(A,b);mem=fQ@sv(rA[1:,1:],fQ)
            ward=.5-me+z*(eR@eR)-2*z*(eR@y)-z*z*(eR@sv(rA,eR))
            cf=cols[:k-1,h+1] # b is orthogonal to interior energy
            Z=sv(A,np.eye(len(A),k-1))[:k-1];src=sv(A,b)[:k-1]
            inc=z*src@np.linalg.solve(np.eye(k-1)-z*Z,src)
            err=max(err,abs(g-ward),abs(g*(z/a+mem)-1),abs(me-m-inc),norm(cf))
            rows.append(dict(z=z,common_current=g,force_memory=mem,
                   normalized_static_term=z/a,projected_face_increment=me-m))
        grid,weights=np.polynomial.legendre.leggauss(16);dens=[]
        for width in (1.e-3,1.e-5):
            points=width*(1+grid)/2;vals=[]
            for freq in points:
                vals.append((fQ@np.linalg.solve(rA[1:,1:]+(1e-9+1j*freq)*np.eye(len(fQ)),fQ)).real)
            dens.append(dict(halfwidth=width,poisson_smoothing=1e-9,pi_times_interval_density=float(weights@vals/2)))
        if cubic_channels:assert err<2e-7,(err,dc_errors)
        return dict(n=n,eps=eps,M=1,order=order,cubic_channels=cubic_channels,dc_diagnostics=dc_errors,dimension=len(A),cuts=indices,variance=a,
             dual_weights=t.tolist(),force_norm=norm(f),outer_storage_norm=norm(eR),
             galerkin_dc=dc,max_error=err,rows=rows,spectral_readings=dens)
    return run(n,eps,order,calc)
if __name__=='__main__':print(json.dumps([board(6,.2,96),board(6,.2,128),board(8,.35,144),board(6,.2,128,False)],indent=2))
