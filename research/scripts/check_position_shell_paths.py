"""True three-dimensional Gibbs sampling. Separate training and validation for
static coefficients; paired path integration and conditional two-site shells."""
import json,numpy as np
from check_reverse import draw
from check_section_response import layer

def case(n,m,seed,count=96):
    K,eps,c,H=layer(n,m);D=m*m;N=n+1;I=np.arange(1,n-1);face=np.r_[:D,n*D:N*D]
    rng=np.random.default_rng(seed);chol=np.linalg.cholesky(np.linalg.inv(K))
    def pull(B):
        q,p,*_=draw(rng,B,chol,eps);return q[::2],p[::2]
    def cov(q):
        q=q.reshape(-1,N,D);v=(q[:,I]-q[:,I+1])/2;G=np.zeros((len(I),len(I)));v3=0.
        h=np.zeros_like(q);h[:,I]-=q[:,I+1]**3;h[:,I+1]+=q[:,I]**3
        for k,i in enumerate(I):
            z=np.zeros_like(q);z[:,i]=-q[:,i+1];z[:,i+1]=q[:,i]
            G[:,k]=(v*(z[:,I]+z[:,I+1])).mean((0,2))
        return G,(v*(h[:,I]+h[:,I+1])).mean((0,2))
    G,v=cov(np.concatenate([pull(32)[0] for _ in range(16)]))
    weights=np.linalg.solve(G,v);W=weights[None,:,None]
    def obs(q,p):
        F=(q@K+eps*q**3).reshape(-1,N,D);q=q.reshape(-1,N,D);p=p.reshape(-1,N,D)
        lo=q[:,I];hi=q[:,I+1];xo=lo**3-W*lo;xi=hi**3-W*hi
        red=lambda a:eps/(2*m)*a.sum((1,2))
        y=red(p[:,I+1]*xo-p[:,I]*xi);ph=red(F[:,I+1]*xo-F[:,I]*xi)
        b=red(3*(lo**2-hi**2)*p[:,I+1]*p[:,I])
        return y,ph,b
    cut=n//2
    def J(q,p):
        q=q.reshape(-1,N,D);p=p.reshape(-1,N,D)
        return ((p[:,cut]+p[:,cut+1])*(q[:,cut]-q[:,cut+1])).sum(1)/(2*m)
    def step(q,p,z,h,lam,v=None,w=None):
        for turn in (0,1):
            chi=eps*(q**3-3*c*q)
            if v is not None:w-=h/2*(v@H+chi)
            p-=h/2*(q@H+lam*chi)
            if turn==0:
                q+=h*p/2
                if v is not None:v+=h*w/2;w[:,face]*=np.exp(-h);v+=h*w/2
                p[:,face]=np.exp(-h)*p[:,face]+np.sqrt(-np.expm1(-2*h))*z
                q+=h*p/2
    def shell(x): # all other positions fixed, pair energy above minimum
        ids=[(cut+1)*D,cut*D];k=K[np.ix_(ids,ids)];a=x@K[:,ids]-x[ids]@k
        def F(q):return q@k+a+eps*q**3
        def U(q):return .5*np.sum((q@k)*q,-1)+q@a+eps*np.sum(q**4,-1)/4
        center=x[ids].copy()
        for _ in range(12):center-=np.linalg.solve(k+np.diag(3*eps*center**2),F(center))
        out=[]
        for surplus in (.3,3.,12.):
            th=np.arange(256)*2*np.pi/256;v=np.stack([np.cos(th),np.sin(th)],axis=1)
            low=np.zeros(len(th));high=np.full(len(th),np.sqrt(2*surplus)+.01)
            for _ in range(50):
                rr=(low+high)/2;q=center+rr[:,None]*v
                lt=U(q)-U(center)<surplus;low=np.where(lt,rr,low);high=np.where(lt,high,rr)
            rr=(low+high)/2;q=center+rr[:,None]*v;f=F(q);speed=np.sum(f*v,axis=1)/rr
            fc=q**3-weights[cut-1]*q;source=f[:,0]*fc[:,1]-f[:,1]*fc[:,0]
            freq=1/np.mean(1/speed);mean=np.mean(source/speed)*freq
            assert freq>=6-1e-10 and abs(mean)<1e-10
            out.append([surplus,freq,mean,np.mean(abs(source)/speed)*freq])
        return out
    dec=np.exp(-1/32);rows=[];qs=[];sh=None
    for _ in range(count//16):
        q,p=pull(16);qs.append(q)
        if sh is None:sh=shell(q[0])
        init,ph,b=obs(q,p);noise=rng.normal(size=(n*32,len(q),len(face)));pair=[]
        for kk,h in enumerate((1/16,1/32)):
            Z=(dec*noise[::2]+noise[1::2])/np.sqrt(1+dec**2) if kk==0 else noise
            states=[(q.copy(),p.copy()) for _ in range(4)]
            vv=np.zeros_like(q);ww=np.zeros_like(q);acc=0.;old=b-ph;mid=np.zeros((4,len(q)))
            for j,z in enumerate(Z):
                for j0,((x,y),lm) in enumerate(zip(states,[1.,0.,.1,.05])):
                    step(x,y,z,h,lm,vv if j0==1 else None,ww if j0==1 else None)
                yy,pp,bb=obs(*states[0]);acc+=h*(old+bb-pp)/2;old=bb-pp
                tau=(j+1)*h/n;weight=np.sin(2*np.pi*(tau-.5))**2 if tau>=.5 else 0.
                if weight:
                    jj=[J(*s) for s in states];qh,pht=states[1];tang=J(vv,pht)+J(qh,ww)
                    mid+=h*weight*ph*np.stack([jj[0]-jj[1],tang,(jj[2]-jj[1])/.1-tang,(jj[3]-jj[1])/.05-tang])
            pair.append(np.vstack([yy-init-acc,mid]))
        rows.append(np.array(pair).transpose(2,0,1))
    a=np.concatenate(rows);GH,vH=cov(np.concatenate(qs));rms=np.sqrt((a**2).mean(0))
    assert rms[1,0]<.40*rms[0,0] and rms[1,4]<.7*rms[1,3]
    return dict(n=n,M=m,eps=eps,seed=seed,training=512,validation=count,weights=weights.tolist(),
      max_holdout_current_pairing=float(np.max(abs(GH@weights-vH))),
      shell_columns=['energy_above_min','angular_frequency','mean_source','mean_absolute_source'],
      shell=sh,path_drift_rms=rms[:,0].tolist(),midwindow_signed_true_minus_H_and_first=a[:,1,1:3].mean(0).tolist(),
      midwindow_se=(a[:,1,1:3].std(0,ddof=1)/np.sqrt(count)).tolist(),forward_difference_rms=rms[:,3:5].tolist())
if __name__=='__main__':print(json.dumps([case(n,m,124000+n*10+m) for n,m in [(6,3),(8,3),(8,4)]],indent=2))
