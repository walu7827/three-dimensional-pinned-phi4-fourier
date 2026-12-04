"""R119. Original 3D slabs, two face baths. Pathwise weighted second derivative
of p^T Omega grad U; record the raw homogeneous sixth piece separately."""
import json,numpy as np
from check_section_response import layer
from check_reverse import draw
def run(n,m,seed,count=384,batch=32):
    K,e,_,_=layer(n,m);D=m*m;V=len(K);rng=np.random.default_rng(seed)
    face=np.r_[0:D,n*D:(n+1)*D];chol=np.linalg.cholesky(np.linalg.inv(K));om=np.zeros((V,V))
    cuts=sorted(set([2,n-3]));ix=np.arange(D)
    for i in cuts:om[i*D+ix,(i+1)*D+ix]=1;om[(i+1)*D+ix,i*D+ix]=-1
    om/=np.linalg.norm(om);cut=cuts[0]
    def obs(q,p):
        q2=q*q;q3=q2*q;F=q@K+e*q3;po=p@om;hf=p@K+3*e*q2*p
        f=(po*F).sum(1);g=-(po*hf).sum(1)
        tg=6*e*(q*p*p*po).sum(1)-((F@om)*hf+po*(F@K+3*e*q2*F)).sum(1)
        raw=-3*e**2*((q3@om)*q2*p+po*q3*q2).sum(1)
        return f,g,tg,raw
    def step(q,p,h,z):
        p-=h/2*(q@K+e*q**3);q+=h/2*p
        p[:,face]=np.exp(-h)*p[:,face]+np.sqrt(-np.expm1(-2*h))*z
        q+=h/2*p;p-=h/2*(q@K+e*q**3)
    t=n;out=[];dec=np.exp(-1/32)
    for _ in range(count//batch):
        q,p,*_=draw(rng,batch,chol,e);q=q[::2];p=p[::2];f0,g0,t0,s0=obs(q,p)
        b=(p[:,:D]**2-p[:,-D:]**2).sum(1)/(2*m)
        a=cut*D+ix;j=-((q[:,a+D]-q[:,a])*(p[:,a+D]+p[:,a])).sum(1)/(2*m)
        paths=[(q.copy(),p.copy()) for _ in range(2)]
        acc=np.zeros((2,batch,2));prev=np.stack([t0,s0],axis=-1)
        old=np.stack([prev,prev])
        for l in range(16*n):
            a,bn=rng.normal(size=(2,batch,len(face)))
            for v,(q,p) in enumerate(paths):
                h=1/(16*(1+v))
                for k,z in enumerate([(dec*a+bn)/np.sqrt(1+dec**2)] if v==0 else [a,bn]):
                    ti=l/16+k*h;step(q,p,h,z);f,g,t1,s1=obs(q,p)
                    nxt=np.stack([t1,s1],axis=-1)
                    acc[v]+=h/2*((1-ti/t)*old[v]+(1-(ti+h)/t)*nxt);old[v]=nxt
        resid=np.stack([acc[v,:,0]-g0-(obs(*path)[0]-f0)/t for v,path in enumerate(paths)],axis=1)
        out.append(np.column_stack([f0*j,b*acc[1,:,0],b*acc[1,:,1],j*acc[1,:,0],j*acc[1,:,1],
                                    resid[:,0]**2,resid[:,1]**2]))
    A=np.concatenate(out);target=-1/np.sqrt(2*len(cuts))
    return dict(n=n,M=m,eps=e,paths=count,seed=seed,physical_time=t,ordered_cuts=cuts,
                 contact_exact=float(target),columns=['initial_contact','face_full','face_raw_six','cut_full','cut_raw_six'],
                 mean=A[:,:5].mean(0).tolist(),se=(A[:,:5].std(0,ddof=1)/np.sqrt(count)).tolist(),
                 pathwise_identity_rms_coarse_fine=np.sqrt(A[:,5:].mean(0)).tolist())
if __name__=='__main__':print(json.dumps([run(n,m,11900+n*10+m) for n,m in [(5,3),(6,3),(7,4)]],indent=2))
