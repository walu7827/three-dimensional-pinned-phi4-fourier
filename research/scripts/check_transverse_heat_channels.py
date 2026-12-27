"""Independent held-out original slab paths, resolved by transverse orbit.
Compare the endpoint-completed position integral to face-only integration,
including its stochastic integral. Keep the fitted stiffness fixed along a path."""
import json
import numpy as np
from check_reverse import stiffness,draw

def run(n,M,seed,count=768,train=8192):
    rng=np.random.default_rng(seed);N=n+1;D=M*M;e=n**-.5
    K0=stiffness(n,M);ch=np.linalg.cholesky(np.linalg.inv(K0))
    def ft(q):return np.fft.fft2(q.reshape(-1,N,M,M),axes=(-2,-1),norm='ortho').reshape(-1,N,D)
    def faceft(q):return np.fft.fft2(q.reshape(-1,2,M,M),axes=(-2,-1),norm='ortho').reshape(-1,2,D)
    I=np.eye(N);Z=0*I;s=np.zeros(N);s[0]=1;s[-1]=-1
    F=[0,n];idx=np.r_[np.arange(D),np.arange(D*n,D*N)]
    neg=np.array([(-(k//M)%M)*M+(-(k%M)%M) for k in range(D)])
    orbits=[list(dict.fromkeys((k,int(neg[k])))) for k in range(D) if k<=neg[k]]
    d=np.array([len(a) for a in orbits])
    def fit():
        cv=np.zeros((D,N,N))
        for _ in range(train//128):
            Q=ft(draw(rng,128,ch,e)[0][::2]);cv+=np.einsum('sjk,slk->kjl',Q.conj(),Q).real/train
        cv=(cv+cv[:,::-1,::-1])/2;K=np.linalg.inv(cv);Ls=[];Ps=[];Qs=[];B=np.block([[Z,Z],[Z,np.diag(s)/M]])
        for k in range(D):
            A=np.block([[Z,I],[-K[k],-np.diag(abs(s))]])
            lam,V=np.linalg.eig(A);U=np.linalg.inv(V)
            X=(U.T@(-(V.T@B@V)/(lam+lam[:,None]))@U).real
            assert np.max(abs(A.T@X+X@A+B))<2e-9
            Ls.append(X[N:,:N]);Ps.append(X[N:,N:]);Qs.append(X[:N,:N])
        return K,np.array(Ls),np.array(Ps),np.array(Qs)
    fits=[fit(),fit()]
    def inner(A,B):return np.einsum('sxk,sxk->sk',A.conj(),B).real
    def mult(K,Q):return np.einsum('kij,sjk->sik',K,Q,optimize=True)
    def read(q,p,fit):
        Q,P=ft(q),ft(p);K,L,PP,QQ=fit;LQ=mult(L,Q);PPv=mult(PP,P);force=ft(q@K0+e*q**3)-mult(K,Q)
        uu=inner(force,LQ);uo=inner(force,PPv)
        # Traces of the face drift cancel by mirror oddness in each mode.
        drift=inner(P[:,F],PPv[:,F]-LQ[:,F])-(abs(P[:,0])**2-abs(P[:,n])**2)/(2*M)
        end=inner(P,LQ);return np.stack([uu,drift,uo]),np.stack([end,(inner(Q,mult(QQ,Q))+inner(P,PPv))/2]),LQ[:,F]
    h=1/32;out=[]
    for _ in range(count//32):
        q,p=draw(rng,32,ch,e)[:2];q=q[::2];p=p[::2]
        states=[(q.copy(),p.copy()),(q.copy(),p.copy())];orig=[read(q,p,f) for f in fits]
        prev=[[o[0] for o in orig] for _ in states];a=np.zeros((2,2,3,32,D));heat=np.zeros((2,32,D));mm=np.zeros((2,2,32,D))
        sample=np.zeros((2,2,2,32,3,len(d)))
        for it in range(32*n):
            z1,z2=rng.standard_normal((2,32,2*D))
            # Couple Brownian increments directly for the Ito integral. Use
            # exact OU variance at each step; the OU coupling then differs
            # from exact whole-step OU noise by O(h) in rms.
            zc=(z1+z2)/np.sqrt(2)
            for b,ns in enumerate(((z1,z2),(zc,))):
                dt=h*(b+1);q,p=states[b]
                for j,noise in enumerate(ns):
                    p-=dt/2*(q@K0+e*q**3);q+=dt/2*p
                    # q has finite variation. Its midpoint value gives the same Ito limit.
                    Q=ft(q);nz=faceft(noise)
                    for f,fit0 in enumerate(fits):mm[b,f]+=np.sqrt(2*dt)*inner(mult(fit0[1],Q)[:,F],nz)
                    pb=abs(faceft(p[:,idx]))**2
                    p[:,idx]=np.exp(-dt)*p[:,idx]+np.sqrt(-np.expm1(-2*dt))*noise
                    dp2=abs(faceft(p[:,idx]))**2-pb;heat[b]+=(dp2[:,0]-dp2[:,1])/(4*M)
                    q+=dt/2*p;p-=dt/2*(q@K0+e*q**3)
                    for f,fit0 in enumerate(fits):
                        vv,end,_=read(q,p,fit0);a[b,f]+=dt/2*(vv+prev[b][f]);prev[b][f]=vv
                        if j+1==len(ns) and it+1 in (16*n,32*n):
                            t=(it+1)/16
                            delta=end-orig[f][1];arr=np.stack((a[b,f,0]+delta[0],a[b,f,1]+mm[b,f],heat[b]-delta[1]-a[b,f,2]))/np.sqrt(2*t)
                            sample[b,f,int(it+1==32*n)]=np.stack([arr[:,:,orb].sum(axis=-1) for orb in orbits],axis=-1).transpose(1,0,2)
        out.append(sample)
    v=np.concatenate(out,axis=3)
    def extract(x,fit):
        g=x[:,:,0,:];mat=np.einsum('tbi,tbj->tij',g,g)/count
        vtot=g.sum(-1);rows=g*vtot[:,:,None];w=np.sqrt(D/d)
        Gk=1/(2*D)-(fit[2][:,0,0]-fit[2][:,-1,-1])/(2*M)
        G=np.array([Gk[orb].sum() for orb in orbits])
        comp=x[:,:,2,:];budget=mat+np.einsum('tbi,tbj->tij',comp,comp)/count
        samples=vtot**2+comp.sum(-1)**2-G.sum()
        return dict(matched_quadratic_budget=G.tolist(),budget_error_operator_per_mode=np.linalg.norm((budget-np.diag(G))*w[:,None]*w[None,:],axis=(1,2),ord=2).tolist(),
            total_budget_error=samples.mean(1).tolist(),se_total_budget_error=(samples.std(1,ddof=1)/np.sqrt(count)).tolist(),full_square=np.mean(vtot**2,axis=1).tolist(),channel_with_full=rows.mean(1).tolist(),
            se_channel_with_full=(rows.std(1,ddof=1)/np.sqrt(count)).tolist(),
            largest_normalized_eigenvalue=np.linalg.eigvalsh(mat*w[:,None]*w[None,:])[:,-1].tolist(),
            face_record_rms_error=np.sqrt(np.mean((g-x[:,:,1,:])**2,axis=(1,2))).tolist())
    return dict(n=n,M=M,seed=seed,paths=count,independent_covariance_draws_per_fit=train,steps=[h,2*h],
        times=[n,2*n],orbit_sizes=d.tolist(),fine=extract(v[0,0],fits[0]),coarse=extract(v[1,0],fits[0]),independent_fit=extract(v[0,1],fits[1]))
if __name__=='__main__':print(json.dumps([run(3,2,139032),run(4,3,139043)],indent=2))
