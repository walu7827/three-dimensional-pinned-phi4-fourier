"""R113. Mirror-sector Galerkin matrices with true finite-path Gibbs quadrature."""
import json, numpy as np
from check_zero_width import gibbs_matrix

def run(N,order):
    n=N-1;e=.2;_,_,_,basis,k,gram,raw,op,mat=gibbs_matrix(order,N,e)
    L=np.linalg.inv(np.linalg.cholesky(gram));K=n*L@raw@L.T
    sym=(K+K.T)/2;I=np.eye(len(K));solve=np.linalg.solve
    par=np.array([(-1.)**sum(i>=N for i in z[0][1]) for z in basis])
    B=(np.sqrt(n)*L@mat(basis,[[(.5,(N,N)),(-.5,(2*N-1,2*N-1))]]))[:,0]
    theta=np.diag(par);J=K@theta
    assert np.linalg.norm(J-J.T)<5.e-9
    lo=I[:,:k];hi=I[:,k:k+(len(K)-k)//5];x=lo@solve(K[:k,:k],B[:k])
    dt=hi-lo@solve(K[:k,:k],K[:k]@hi)
    trial=x+dt@np.linalg.lstsq(np.vstack(((K@dt)[k:],.12*np.eye(dt.shape[1]))),
                          np.r_[(B-K@x)[k:],np.zeros(dt.shape[1])],rcond=None)[0]
    w=K@trial-B;xs=solve(K,B);G=.5-B@xs;gp=.5-B@trial
    cuts=[];errors=[]
    for j in range(n):
        pr=np.where(np.arange(N)<=j,.5,-.5);pr=(pr-pr[::-1])/2
        E=[];fl=[]
        for i,a in enumerate(pr):
            E.extend([(.5*a,(i,i)),(.5*a,(N+i,N+i)),(a*e/4,(i,)*4)])
        for i,(a,b) in enumerate(zip(pr,pr[1:])):
            c=(a+b)/4;E.extend([(c,(i,i)),(c,(i+1,i+1)),(-2*c,(i,i+1))])
            fl.extend([((a-b)*sg*.5,(N+t,h)) for t in (i,i+1) for h,sg in [(i,1),(i+1,-1)]])
        pos=(L@mat(basis,[E]))[:,0]/np.sqrt(n)
        flux=np.sqrt(n)*(L@mat(basis,[fl]))[:,0];errors.append(np.linalg.norm(K@pos-B-flux))
        cuts.append((pos,flux))
    rows=[]
    for i,j in [(0,0),(0,n//2),(n//2,n//2)]:
        a,u=cuts[i];b,v=cuts[j];x0=solve(K,u);y0=solve(K,v)
        E0=x0@sym@y0;errors.append(abs(G-E0))
        for z in [.4,.08,.016]:
            D=solve(K,I)-solve(K+z*I,I)
            x1=solve(K+z*I,u);y1=solve(K+z*I,v)
            boundary=E0-x1@sym@y1-z*(x1@y1)
            errors.append(abs(u@D@v-boundary))
            c=a-trial;d=b-trial
            rem=(theta@c)@K@D@w+(theta@w)@D@K@d+(theta@c)@K@D@K@d
            recon=(par*trial)@w-(par*w)@solve(K+z*I,w)+boundary+rem
            errors.append(abs(recon-(G-gp)))
            lam,Q=np.linalg.eigh(J);ns=abs(lam)<=z;project=Q[:,ns]@Q[:,ns].T
            errors.append(abs((par*trial)@w-(w@Q)@((Q.T@w)/lam)-(G-gp)))
            rows.append(dict(i=i,j=j,z=z,dc=G,trial=gp,cut_dc=E0,
                cut_regularized=float(u@x1) if i==j else float(u@y1),signed_cut_difference=boundary,
                correction=rem,slow_dimension=int(sum(ns)),slow_source=float(np.linalg.norm(project@w))))
    err=float(max(errors));assert err<5.e-9,(N,order,err)
    return dict(N=N,order=order,largest_error=err,rows=rows)

def hartree(n,m):
    from check_interior_heat import reference
    _,Kh,_,A,_,_=reference(n,m,n**-.5);V=len(Kh);D=m*m
    cov=np.linalg.inv(Kh);cols=np.vstack([cov,np.zeros_like(cov)]);I=np.eye(2*V)
    eps=n**-.5;rows=[]
    for cut in [0,n//2]:
        G=np.zeros_like(A)
        for u in range(D):
            i=cut*D+u;j=i+D
            for p in [V+i,V+j]:
                for q,s in [(i,1.),(j,-1.)]:G[q,p]+=s*np.sqrt(n)/(4*m);G[p,q]=G[q,p]
        for z in [0.,.5,.05,.005]:
            # Solve the harmonic crossing-time Lyapunov equation by Cayley doubling.
            At=A-z*I/(2*n);U=np.linalg.inv(I-At/8);R=2*U-I
            C=U.T@G@U/(4*n)
            for _ in range(85):
                if np.linalg.norm(R,np.inf)<1.e-14:break
                C=C+R.T@C@R;R=R@R
            else:raise ValueError('Lyapunov tail')
            C=(C+C.T)/2;old=cols.T@C
            contraction=6*n*eps*np.diag(old[:,V:])
            expected=-3*eps*z*np.diag(old@cols)
            err=max(np.max(abs(contraction-expected)),np.max(abs(-n*(A.T@C+C@A)+z*C-G)))
            assert err<1.e-9,(n,m,z,err)
            rows.append(dict(cut=cut,z=z,quadratic_coefficient_norm=np.linalg.norm(contraction),max_error=err))
    return dict(n=n,M=m,epsilon=eps,rows=rows)

def generator_jets(N=5):
    # Full backward generators, including OU drift and diffusion. M=1 here.
    from collections import defaultdict
    from check_section_response import layer
    K,ep,c,H=layer(N-1,1);V=N;rng=np.random.default_rng(113090)
    q=rng.normal(size=(5,N));p=rng.normal(size=(5,N));state=np.c_[q,p]
    def act(poly,M,e):
        out=defaultdict(float)
        for ix,coef in poly.items():
            for pos,y in enumerate(ix):
                rest=ix[:pos]+ix[pos+1:]
                def add(i,cc):out[tuple(sorted(rest+i))]+=coef*cc
                if y<N:add((y+N,),1);continue
                i=y-N
                for k in np.flatnonzero(M[i]):add((k,),-M[i,k])
                if e:add((i,i,i),-e)
                if i in (0,N-1):
                    add((y,),-1)
                    if y in rest:
                        rr=list(rest);rr.remove(y);out[tuple(rr)]+=coef*rest.count(y)
        return {i:x for i,x in out.items() if x}
    def grad(poly,z):
        val=np.zeros(len(state))
        for ix,coef in poly.items():
            if z not in ix:continue
            rr=list(ix);rr.remove(z);val+=coef*ix.count(z)*np.prod(state[:,rr],axis=1)
        return val
    errs=[]
    for F in [0,N-1]:
        for d in range(3):
            i=d if F==0 else N-2-d
            I={tuple(sorted((q,p))):s for p in (N+i,N+i+1) for q,s in ((i,.5),(i+1,-.5))}
            a=h=I;k=2*d+2;sig=-1 if F==0 else 1
            path=list(range(d+1)) if F==0 else list(range(N-1-d,N))
            chi=q**3-3*c*q;rhs=ep/2*(3*(q[:,i+1]-q[:,i])*(q[:,path]**2-c[path]).sum(1)
                 +k*(k-1)/2*(chi[:,i+1]-chi[:,i])+k*sig*(chi[:,i]+chi[:,i+1]))
            for t in range(k+1):
                dif=grad(a,N+F)-grad(h,N+F);errs.append(float(np.max(abs(dif-(rhs if t==k else 0)))))
                if t<k:a=act(a,K,ep);h=act(h,H,0)
    err=max(errs);assert err<1.e-8,err
    return dict(layers=N,states=len(q),max_error=err)

if __name__=='__main__':
    print(json.dumps(dict(ou_jets=generator_jets(),galerkin=[run(n,k) for n in (4,5) for k in (96,128)],
                          hartree=[hartree(n,m) for n,m in [(4,3),(6,4)]]),indent=2))
