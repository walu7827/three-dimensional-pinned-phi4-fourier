"""True one-column Gibbs polynomial matrix. A finite Hankel test with the
first off-diagonal admits an explicit quartic face correction. No DC fit."""
import json,numpy as np
from check_section_resistance import board

def run(n,eps,order,beta=.25):
    def ext(q,p,en,ends,add,mul,pair,T):
        N=n+1;K=np.eye(N)+np.diff(np.eye(N),axis=0).T@np.diff(np.eye(N),axis=0)
        S=beta*(np.eye(N,k=-1)-np.eye(N,k=1));J=np.eye(N)[::-1];I=np.eye(N)
        def lin(x,c):return add(*[(v,a) for v,a in zip(x,c) if a])
        def bil(x,M,y):return add(*[(mul(x[i],y[j]),M[i,j]) for i,j in zip(*np.nonzero(M))])
        q2=[mul(v,v) for v in q];q3=[mul(x,y) for x,y in zip(q,q2)]
        F=[add((lin(q,K[i]),1),(q3[i],eps)) for i in range(N)]
        t=add((bil(p,S,F),.5));Sf=S.copy();Sf[1:-1]=0;tf=add((bil(p,Sf,F),.5))
        P=np.zeros_like(K);P[0,0]=1-beta;P[0,1]=P[1,0]=beta
        c=np.zeros(N);c[0]=-beta;c[1]=1-2*beta;c[2]=beta
        B=P@K+np.outer(I[0],c);assert np.linalg.norm(B-B.T)<1e-13
        P=P-J@P@J;B=B-J@B@J
        g=add((bil(p,P,p),.25),(bil(q,B,q),.25),
              (mul(q[1],q3[0]),eps*beta/2),(mul(q[-2],q3[-1]),-eps*beta/2))
        D=np.zeros_like(K);D[0,0]=D[-1,-1]=1
        dg=add((bil(p,D@P+P@D,p),.25))
        lg=add((T(g),1),(dg,-1));L=add((tf,1),(lg,-1))
        P0=add((bil(p,S@K,p),.5))
        # Keep the diffusion constants at both faces together.
        b=add((mul(p[0],p[0]),.5),(mul(p[-1],p[-1]),-.5))
        vols=[];edge=[]
        for i in range(1,N):
            part=mul(mul(p[i],p[i-1]),add((q2[i-1],1),(q2[i],-1)))
            (vols if i not in (1,n) else edge).append((part,1.5*eps*beta))
        bulk=add(*vols);rest=add(*edge)
        d=beta/2;H_L=add((T(L),1),(L,-1))
        errpoly=add((b,1),(dg,-1),(P0,-1),(rest,-1),(H_L,-1))
        j=[add((mul(add((p[i],1),(p[i+1],1)),add((q[i],1),(q[i+1],-1))),.5)) for i in range(n)]
        static=max(abs(pair(t,jj)-d) for jj in j)
        def check(A,extra,b,psi,e):
            tq,gq,Lq,Bq,Er=extra.T;X=tq+e-gq-Lq;w=A@X;kap=X@w
            err=max(static,np.linalg.norm(d*psi+w+Bq-Er),abs(psi@X+1));rows=[]
            for z in (0,.001,.02,.09):
                R=np.linalg.inv(A+z*np.eye(len(A))) if z else np.linalg.pinv(A,rcond=1e-12)
                M=lambda x:float(x@R@x)
                rem=d*psi+w;v=M(Bq);tot=M(psi);me=M(Er)
                eq=M(rem)+2*d-kap+z*(2*d*psi+w)@R@X
                err=max(err,abs(d*d*tot-eq),max(0,abs(np.sqrt(max(v,0))-np.sqrt(max(M(rem),0)))-np.sqrt(max(me,0))))
                rows.append(dict(z=z,total=tot,bulk=v,energy_error=me,corrected=M(rem),
                               signed_cross=float(Bq@R@Er),uncorrected_static=(2*d-kap)/(d*d)))
            assert err<5e-7,(n,err)
            return dict(n=n,eps=eps,order=order,M=1,beta1=beta,current_overlap=d,trial_energy=kap,
                        max_error=err,rows=rows)
        return [t,g,L,bulk,errpoly],check
    return board(n,eps,order,extension=ext)
if __name__=='__main__':print(json.dumps([run(6,.2,96),run(6,.2,128),run(8,.35,144)],indent=2))
