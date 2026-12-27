"""Physical temperature derivative of a connected momentum cumulant.
Finite Neumann sum. The nearest-neighbor correction is estimated on disjoint
Gibbs starts. Two BAOAB steps use the same noise path. Units are those of
the area-normalized mixed bath reading; no DC extrapolation."""
import json
import numpy as np
from check_angular_return import edges
from check_section_response import layer
from check_reverse import draw

def run(n,m,seed,samples=1024):
    K,e,c,H=layer(n,m);N=n+1;D=m*m;V=len(K);I=np.arange(1,n-1)
    a,U=np.linalg.eigh(H);gap=3*np.sqrt(a[0])-np.sqrt(a[-1]);assert gap>.04
    L=(U*a**-.5)@U.T;C=L@L;Cj=np.diag(C)
    v=edges(n,m,8,False)[-1];chol=np.linalg.cholesky(np.linalg.inv(K))
    train,test=np.random.SeedSequence(seed).spawn(2)
    def fit(ts):
        rng=np.random.default_rng(ts)
        q=draw(rng,2048,chol,e)[0][::2].reshape(-1,N,D)
        q=np.concatenate([q,q[:,::-1]])
        h=(q.reshape(-1,V)**3@v.T).reshape(q.shape)
        z=(q[:,I]-q[:,I+1])/2;G=np.zeros((len(I),len(I)))
        for s,j in enumerate(I):
            y=0*q;y[:,j+1]=q[:,j];y[:,j]=-q[:,j+1]
            G[:,s]=np.mean(z*(y[:,I]+y[:,I+1]),axis=(0,2))
        wl=np.linalg.solve(G,np.mean(z*(h[:,I]+h[:,I+1]),axis=(0,2)));w=0*K
        for j,b in zip(I,wl):
            k=j*D+np.arange(D);w[k+D,k]=b;w[k,k+D]=-b
        return w,wl
    pars=[fit(s) for s in train.spawn(2)]
    mats=[(K@v+e*w,-K@w) for w,_ in pars]
    face=np.r_[np.arange(D),np.arange(n*D,V)];sg=np.repeat([1.,-1.],D)
    rng=np.random.default_rng(test);res=[];cut=n//2;left=slice(cut*D,(cut+1)*D);right=slice((cut+1)*D,(cut+2)*D)
    def read(q,p,h,k):
        # h,k are pathwise derivatives with respect to the physical temperature difference.
        x=p@L;y=k@L;out=[]
        for A,B in mats:
            for b,d,pure in [(q,h,False),(x,y,True)]:
                ba=b@A;da=d@A
                val=(da*b**3+3*ba*b*b*d).sum(1)
                val2=((d@B)*b+(b@B)*d).sum(1)
                if pure:
                    wick=val-3*((da*b+ba*d)*Cj+2*((A*C).sum(0))*b*d).sum(1)
                    out.extend([wick,val+val2-wick])
                else:out.append(val+val2)
        vj=-.5*((k[:,left]+k[:,right])*(q[:,right]-q[:,left])+(p[:,left]+p[:,right])*(h[:,right]-h[:,left])).sum(1)/D
        return np.column_stack([*(t*e/(2*D) for t in out),vj])
    def step(q,p,h,k,dt,xi):
        def kick(q,p,h,k):
            return p-(dt/2)*(q@K+e*q**3),k-(dt/2)*(h@K+3*e*q*q*h)
        p,k=kick(q,p,h,k);q=q+dt/2*p;h=h+dt/2*k
        rr=np.exp(-dt);aa=np.sqrt(-np.expm1(-2*dt));p[:,face]=rr*p[:,face]+aa*xi
        k[:,face]=rr*k[:,face]+aa*(sg/4)*xi
        q=q+dt/2*p;h=h+dt/2*k;p,k=kick(q,p,h,k);return q,p,h,k
    dt=1/24;T=4*n
    for j in range(samples//32):
        q,p=draw(rng,32,chol,e)[:2];q,p=q[::2],p[::2]
        eta=rng.normal(size=(T*24,32,2*D));rho=np.exp(-dt)
        per=[]
        for d,z in [(2*dt,(rho*eta[::2]+eta[1::2])/np.sqrt(1+rho**2)),(dt,eta)]:
            b,v0=q,p;h=0*q;k=0*p;old=read(b,v0,h,k);total=0*old;saved=[]
            for ix,xi in enumerate(z,1):
                b,v0,h,k=step(b,v0,h,k,d,xi);cur=read(b,v0,h,k)
                total+=d*(old+cur)/2;old=cur
                if ix in [round(i*n/d) for i in [1,2,4]]:saved.append(total.copy()/(ix*d))
            per.append(np.stack(saved,1))
        res.append(np.stack(per,1))
    a=np.concatenate(res)
    def ms(x):return dict(mean=x.mean(0).tolist(),se=(x.std(0,ddof=1)/np.sqrt(len(x))).tolist())
    return dict(n=n,M=m,seed=seed,samples=samples,fit_samples_each=2048,Neumann_steps=8,one_three_gap=float(gap),time_over_n=[1,2,4],steps=[1/12,1/24],columns=['f_fit1','Wick4_fit1','Wick2_fit1','f_fit2','Wick4_fit2','Wick2_fit2','bond'],weights=[l.tolist() for _,l in pars],fine=ms(a[:,1]),coarse_minus_fine=ms(a[:,0]-a[:,1]))
if __name__=='__main__':print(json.dumps([run(3,3,147303),run(4,3,147403)],indent=2))
