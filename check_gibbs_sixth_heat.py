"""R118. A true sixth-degree face source and finite-time heat on the original
3D board. Position regression uses two independent equilibrium samples.
The reported trajectory SE is conditional on that fit."""
import json,numpy as np
from check_section_response import layer
from check_reverse import draw
def run(n,m,seed,count=1024,train=4096):
    K,e,c,H=layer(n,m);N=n+1;d=m*m;V=N*d;chol=np.linalg.cholesky(np.linalg.inv(K))
    face=np.r_[0:d,n*d:V];sg=np.repeat([1.,-1.],d);batch=32
    def fit(sd):
        rng=np.random.default_rng(sd);G=np.zeros_like(K);C=0*G
        for _ in range(train//128):
            q,p,*_=draw(rng,128,chol,e);q=q[::2];G+=q.T@q;C+=q.T@(q**3)
        def sym(a):
            x=a.reshape(N,m,m,N,m,m);u=0*x
            for i in range(m):
                for j in range(m):
                    u+=np.roll(x,(i,j,i,j),axis=(1,2,4,5))/d
            return ((u+u[::-1,:,:,::-1,:,:])/2).reshape(V,V)
        return np.linalg.solve(sym(G),sym(C))[:,face]
    fits=[fit(seed+j) for j in (1,2)];rng=np.random.default_rng(seed);times=np.array([.5,1.,2.])*n
    def heat(p):return np.sqrt(n)/(2*m)*(p[:,face]**2@sg)
    def advance(q,p,h,z,true):
        force=(lambda x:x@K+e*x**3) if true else (lambda x:x@H)
        p-=h/2*force(q);q+=h/2*p;p[:,face]=np.exp(-h)*p[:,face]+np.sqrt(-np.expm1(-2*h))*z
        q+=h/2*p;p-=h/2*force(q)
    out=[]
    for _ in range(count//batch):
        q,p,*_=draw(rng,batch,chol,e);q=q[::2];p=p[::2]
        src=np.stack([4*e/(m*np.sqrt(48))*(((p[:,face]**3-3*p[:,face])*(q[:,face]**3-q@a))@sg)
                      for a in fits],axis=1)
        paths=[[(q.copy(),p.copy()) for _ in range(2)] for _ in range(2)]
        integ=np.zeros((2,2,batch,3));dec=np.exp(-1/32)
        for a in range(32*n):
            u,v=rng.normal(size=(2,batch,len(face)))
            for j,branch in enumerate(paths):
                h=1/(16*(j+1))
                for tr,(x,y) in enumerate(branch):
                    for k,z in enumerate([(dec*u+v)/np.sqrt(1+dec**2)] if j==0 else [u,v]):
                        t=a/16+k*h;old=heat(y)[:,None]*np.maximum(0,1-t/times)
                        advance(x,y,h,z,tr)
                        integ[j,tr]+=(old+heat(y)[:,None]*np.maximum(0,1-(t+h)/times))*h/(2*n)
        out.append((integ[:,1]-integ[:,0])[:,:,None,:]*src[None,:,:,None])
    a=np.concatenate(out,axis=1);stats=lambda x:dict(mean=x.mean(0).tolist(),se=(x.std(0,ddof=1)/len(x)**.5).tolist())
    return dict(n=n,M=m,epsilon=e,seed=seed,fit_seeds=[seed+1,seed+2],fit_size_each=train,paths=count,
                times=times.tolist(),fine=stats(a[1].mean(1)),fit1_minus_fit2=stats(a[1,:,0]-a[1,:,1]),
                fine_minus_coarse=stats(a[1].mean(1)-a[0].mean(1)))
if __name__=='__main__':print(json.dumps([run(n,m,11800+n*10+m) for n,m in ((3,3),(4,3),(5,4))],indent=2))
