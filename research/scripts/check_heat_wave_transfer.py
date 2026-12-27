"""Original Gibbs Langevin board. Resolve the face heat and two separated
axial bond currents by transverse wave pairs using the orthonormal FFT.
Read non-harmonic transfer with shared initial state, clocks and bath noises.
"""
import json,numpy as np
from check_section_response import layer
from check_reverse import draw

def run(n,m,seed,count=576):
    K,e,c,H=layer(n,m);N=n+1;D=m*m;rng=np.random.default_rng(seed)
    chol=np.linalg.cholesky(np.linalg.inv(K));face=np.r_[0:D,n*D:N*D]
    ks=np.arange(D);order=np.minimum(ks,((- (ks//m))%m)*m+(-ks%m));labs=sorted(set(order))
    O=np.array([order==j for j in labs],float).T
    cuts=[max(0,n//4),n-1-max(0,n//4)];batch=24
    four=lambda q:np.fft.fft2(q.reshape(-1,N,m,m),axes=(-2,-1),norm='ortho').reshape(-1,N,D)
    def obs(path):
        q,p=path;q=four(q);p=four(p);v=[]
        for cut in cuts:
            v.append(-np.sqrt(n)/(2*m)*((q[:,cut+1]-q[:,cut]).conj()*(p[:,cut+1]+p[:,cut])).real@O)
        return np.stack(v,axis=1)
    def step(st,h,noise,true):
        q,p=st;force=(lambda x:x@K+e*x**3) if true else (lambda x:x@H)
        p-=h/2*force(q);q+=h/2*p;p[:,face]=np.exp(-h)*p[:,face]+np.sqrt(-np.expm1(-2*h))*noise
        q+=h/2*p;p-=h/2*force(q)
    out={};err=0.
    for _ in range(count//batch):
        q,p,*_=draw(rng,batch,chol,e);q=q[::2];p=p[::2]
        ph=four(p);src=-np.sqrt(n)/(2*m)*(abs(ph[:,0])**2-abs(ph[:,-1])**2)@O
        err=max(err,np.max(abs(src.sum(1)+np.sqrt(n)/(2*m)*((p[:,:D]**2-p[:,-D:]**2).sum(1)))))
        paths=[[[q.copy(),p.copy()] for tr in (0,1)] for lev in (0,1)]
        for t in range(1,n*24+1):
            a,b=rng.normal(size=(2,batch,len(face)));decay=np.exp(-1/32)
            for tr in (0,1):
                step(paths[0][tr],1/16,(decay*a+b)/np.sqrt(1+decay**2),tr)
                step(paths[1][tr],1/32,a,tr);step(paths[1][tr],1/32,b,tr)
            if t not in (8*n,24*n):continue
            for lev,branches in enumerate(paths):
                gg=obs(branches[0]);dd=obs(branches[1])-gg
                def split(v):
                    diag=(src[:,None,:]*v).sum(-1)
                    total=src.sum(-1)[:,None]*v.sum(-1)
                    return np.stack([diag,total-diag],axis=-1)
                out.setdefault((t,lev),[]).extend(np.concatenate([split(gg),split(dd)],axis=-1))
    assert err<3e-12
    rows=[]
    for (t,l),values in sorted(out.items()):
        a=np.array(values);rows.append(dict(time=t/16,dt=1/16/(l+1),mean=a.mean(0).tolist(),
                    se=(a.std(0,ddof=1)/np.sqrt(len(a))).tolist()))
    return dict(n=n,M=m,seed=seed,paths=count,cuts=cuts,columns=['harmonic_same','harmonic_changed',
       'true_minus_harmonic_same','true_minus_harmonic_changed'],rows=rows,parseval_error=float(err))
if __name__=='__main__':
    print(json.dumps([run(n,m,11600+10*n+m) for n,m in ((4,3),(5,4),(6,5))],indent=2))
