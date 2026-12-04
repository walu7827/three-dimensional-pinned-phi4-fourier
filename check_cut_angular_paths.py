"""R120: physical Gibbs starts and face Langevin paths. Finite-time Laplace
readouts with two separate cuts. Symmetric p-q part checked path by path."""
import json
import numpy as np
from check_section_response import layer
from check_reverse import draw

def run(n,m,seed,count=384,batch=32):
    K,eps,_,_=layer(n,m);rng=np.random.default_rng(seed);D=m*m;ix=np.arange(D)
    chol=np.linalg.cholesky(np.linalg.inv(K));face=np.r_[0:D,n*D:(n+1)*D]
    cuts=[max(1,n//3),n-1-max(1,n//3)];O=np.zeros_like(K)
    for c in sorted(set([2,n-3])):
        a=c*D+ix;O[a,a+D]=1;O[a+D,a]=-1
    O/=np.linalg.norm(O);U=(O@K+K@O)/2;S=(O@K-K@O)/2
    def read(q,p):
        angular=((p@U)*q).sum(1);sym=((p@S)*q).sum(1)
        nonlin=eps*((p@O)*q**3).sum(1);Q=((q@S)*q).sum(1)/2
        return np.stack([angular+sym+nonlin,angular,sym,nonlin,Q],axis=1)
    def cut(q,p,c):
        a=c*D+ix
        return -((p[:,a]+p[:,a+D])*(q[:,a+D]-q[:,a])).sum(1)/(2*m)
    def step(q,p,h,z):
        p-=h/2*(q@K+eps*q**3);q+=h/2*p
        p[:,face]=np.exp(-h)*p[:,face]+np.sqrt(-np.expm1(-2*h))*z
        q+=h/2*p;p-=h/2*(q@K+eps*q**3)
    z=.3/n;t=n;dec=np.exp(-1/32);allobs=[];defects=[]
    for _ in range(count//batch):
        q,p,*_=draw(rng,batch,chol,eps);q=q[::2];p=p[::2]
        # Reversal maps <test,P_t source> to -<source,P_t test> for
        # the even face and to +<source,P_t test> for either odd cut.
        src=np.stack([-(p[:,:D]**2-p[:,-D:]**2).sum(1)/(2*m),*[cut(q,p,c) for c in cuts]],axis=1)
        paths=[(q.copy(),p.copy()) for _ in range(2)];raw=read(q,p)
        acc=np.zeros((2,batch,5));old=np.stack([raw.copy(),raw.copy()])
        for i in range(16*t):
            a,b=rng.normal(size=(2,batch,len(face)))
            for u,(q1,p1) in enumerate(paths):
                h=1/(16*(1+u))
                for k,no in enumerate([(dec*a+b)/np.sqrt(1+dec**2)] if u==0 else [a,b]):
                    step(q1,p1,h,no);now=read(q1,p1)*np.exp(-z*(i/16+(k+1)*h))
                    acc[u]+=h*(old[u]+now)/2;old[u]=now
        defects.append((acc[:,:,2]-old[:,:,4]+raw[:,4]-z*acc[:,:,4]).T)
        allobs.append(src[:,:,None]*acc[1,:,None,:4])
    X=np.concatenate(allobs);Y=np.concatenate(defects)
    assert np.max(abs(X[:,:,0]-X[:,:,1:].sum(2)))<1e-10
    rms=np.sqrt(np.mean(Y**2,axis=0))
    assert rms[1]<.45*rms[0]
    return dict(n=n,M=m,cuts=cuts,seed=seed,paths=count,physical_time=t,z=z,eps=eps,
        sources=['face','first_cut','second_cut'],tests=['full','angular','symmetric','quartic'],
        means=X.mean(0).tolist(),standard_errors=(X.std(0,ddof=1)/np.sqrt(count)).tolist(),
        full_minus_angular_se=((X[:,:,0]-X[:,:,1]).std(0,ddof=1)/np.sqrt(count)).tolist(),
        storage_identity_rms_h16_h32=rms.tolist())
if __name__=='__main__':print(json.dumps([run(n,m,12000+10*n+m) for n,m in [(6,3),(8,3),(9,4)]],indent=2))
