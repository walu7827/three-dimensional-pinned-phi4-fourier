"""R122. Independent conditional pairs estimate the true slab contact.
Full microscopic paths check the boundary storage identity with a harmonic
face gauge. No projected-force spectral density is simulated here."""
import json,numpy as np
from check_reverse import draw
from check_section_response import layer

def run(n,m,seed,count=384,batch=32):
    K,eps,_,_=layer(n,m);N=n+1;D=m*m;V=len(K)
    chol=np.linalg.cholesky(np.linalg.inv(K));rng=np.random.default_rng(seed)
    faces=np.r_[0:D,n*D:(n+1)*D]
    def conditional(ix,fx):
        G=np.linalg.inv(K[np.ix_(ix,ix)]);chol0=np.linalg.cholesky(G)
        proj=-G@K[np.ix_(ix,fx)]
        def sample(qf):
            left=np.arange(len(qf));X=np.empty((len(qf),len(ix)));mean=qf@proj.T
            while len(left):
                cand=mean[left]+rng.normal(size=(len(left),len(ix)))@chol0.T
                ok=np.log(rng.random(len(left))) < -eps*(cand**4).sum(1)/4
                X[left[ok]]=cand[ok];left=left[~ok]
            return X[:,:D]
        return sample,G[:D,:D]
    single,G=conditional(np.arange(D,V),np.arange(D))
    both,_=conditional(np.arange(D,n*D),faces)
    H=K[:D,:D]-np.eye(D)
    def obs(q,p):
        X=q.reshape(-1,N,D);P=p.reshape(-1,N,D);qs=X*X
        DL=np.diff(X,axis=1)
        # Layer energy has half each incident spring. Transverse energy
        # sums within the layer and contributes q^T H q/2.
        energy=(P**2+X*(X@H))/2+eps*qs**2/4
        energy[:,1:]+=DL**2/4;energy[:,:-1]+=DL**2/4
        KL=(-qs[:,0]+qs[:,1]-2*X[:,0]*X[:,1])/4
        KR=(-qs[:,-2]+qs[:,-1]+2*X[:,-2]*X[:,-1])/4
        gauge=(X[:,0]*(X[:,0]@G)-X[:,-1]*(X[:,-1]@G))/4
        k=((-KL-KR-energy[:,1]+energy[:,-2])/2-gauge).sum(1)/m
        l=(-P[:,0]*(X[:,1]-X[:,0]@G)+P[:,-1]*(X[:,-2]-X[:,-1]@G)).sum(1)/(2*m)
        sec=-((P[:,1]+P[:,2])*DL[:,1]+(P[:,-3]+P[:,-2])*DL[:,-2]).sum(1)/(4*m)
        return k,sec-l
    def move(q,p,h,z):
        p-=h/2*(q@K+eps*q**3);q+=h/2*p
        p[:,faces]=np.exp(-h)*p[:,faces]+np.sqrt(-np.expm1(-2*h))*z
        q+=h/2*p;p-=h/2*(q@K+eps*q**3)
    out=[];errs=[];dec=np.exp(-1/32)
    for j in range(count//batch):
        q,p,*_=draw(rng,batch,chol,eps);q=q[::2];p=p[::2]
        y=q[:,D:2*D];a=single(q[:,:D]);b=both(q[:,faces])
        # y and a are conditionally independent given the near face;
        # y and b are conditionally independent given both faces.
        out.append(np.stack([((y-a)**2).mean(1)/2,((y-b)**2).mean(1)/2,
            ((y-q[:,:D]@G)**2).mean(1)],axis=1))
        k0,v=obs(q,p);paths=[(q.copy(),p.copy()) for _ in range(2)]
        old=[v,v];sums=np.zeros((2,batch))
        for s in range(16*n):
            a,b=rng.normal(size=(2,batch,len(faces)))
            for u,(q1,p1) in enumerate(paths):
                h=1/(16*(1+u))
                for z in ([(dec*a+b)/np.sqrt(1+dec**2)] if u==0 else [a,b]):
                    move(q1,p1,h,z);_,vv=obs(q1,p1)
                    sums[u]+=h/2*(old[u]+vv);old[u]=vv
        errs.append(np.stack([obs(*state)[0]-k0-sums[u] for u,state in enumerate(paths)],axis=1))
    tab=np.concatenate(out);rms=np.sqrt((np.concatenate(errs)**2).mean(0))
    assert rms[1]<.45*rms[0]
    x=np.arange(128)*2*np.pi/128;h=4*np.sin(x/2)**2;b=3+h[:,None]+h[None,:]
    s=np.mean(2/(b+np.sqrt(b*b-4)))
    return dict(n=n,M=m,epsilon=eps,seed=seed,paths=count,physical_time=n,columns=['one_face_conditional_variance','two_faces_conditional_variance','linear_harmonic_fit_error'],
        mean=tab.mean(0).tolist(),se=(tab.std(0,ddof=1)/np.sqrt(count)).tolist(),harmonic_open_static=float(np.trace(G)/D),
        half_space_static_128=float(s),half_space_contact=float(2+2/s),pathwise_storage_rms_h16_h32=rms.tolist())
if __name__=='__main__':print(json.dumps([run(n,m,12200+10*n+m) for n,m in [(6,3),(8,3),(9,4)]],indent=2))
