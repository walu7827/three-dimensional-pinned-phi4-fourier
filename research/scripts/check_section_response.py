"""R113. True Gibbs, original open slab, shared-noise Hartree first insertion. No DC fit."""
import json, math, numpy as np
from check_reverse import stiffness,draw

def layer(n,m):
    K=stiffness(n,m);eps=n**-.5
    c=np.diag(np.linalg.inv(K)).copy()
    for _ in range(80):
        nxt=np.diag(np.linalg.inv(K+np.diag(3*eps*c)))
        if np.max(abs(nxt-c))<2.e-14:break
        c=nxt.copy()
    return K,eps,c,K+np.diag(3*eps*c)

def jets(n,m,seed):
    K,e,c,H=layer(n,m);D=m*m;rng=np.random.default_rng(seed)
    q,p,*_=draw(rng,4,np.linalg.cholesky(np.linalg.inv(K)),e)
    q,p=q[::2],p[::2];rows=[]
    for F in [0,n]:
        z=F*D;v=np.zeros_like(p);v[:,z]=1.
        maxk=2*min(n-1,3)+2
        def expand(M,ep):
            Q=[q,p];U=[np.zeros_like(q),v]
            for k in range(maxk):
                q3=sum(Q[a]*Q[b]*Q[k-a-b] for a in range(k+1) for b in range(k-a+1))
                dq3=sum(3*Q[a]*Q[b]*U[k-a-b] for a in range(k+1) for b in range(k-a+1))
                den=(k+1)*(k+2);Q.append((-Q[k]@M-ep*q3)/den);U.append((-U[k]@M-ep*dq3)/den)
            return Q,U
        def coef(series,i,col,k):
            Q,U=series;a=i*D+col;b=a+D
            return -math.factorial(k)*sum((t+1)*((U[t+1][:,a]+U[t+1][:,b])*
                (Q[k-t][:,b]-Q[k-t][:,a])+(Q[t+1][:,a]+Q[t+1][:,b])*
                (U[k-t][:,b]-U[k-t][:,a])) for t in range(k+1))/2
        act=expand(K,e);har=expand(H,0.)
        for d in range(min(n,4)):
            i=(d if F==0 else n-1-d);a=i*D;b=a+D;k=2*d;sign=(-1 if F==0 else 1)
            path=[l*D for l in (range(d+1) if F==0 else range(n-d,n+1))]
            chi=q**3-3*c*q;dif=q[:,b]-q[:,a]
            first=e/2*(3*dif*(q[:,path]**2-c[path]).sum(axis=1)+math.comb(k+2,2)
                       *(chi[:,b]-chi[:,a])+(k+2)*sign*(chi[:,a]+chi[:,b]))
            leading=coef(act,i,0,k)
            err=max(np.max(abs(leading+dif/2)),np.max(abs(coef(act,i,0,k+2)-coef(har,i,0,k+2)-first)))
            for j in range(k):
                for col in [0,1]:err=max(err,float(np.max(abs(coef(act,i,col,j)))))
            err=max(err,float(np.max(abs(coef(act,i,1,k)))))
            assert err<1.e-8,(F,i,err)
            rows.append(dict(face=F,depth=d,max_abs=float(err),first_insertion_rms=float(np.mean(first**2)**.5)))
    return rows

def response(n,m,seed,count=768,batch=48):
    K,e,c,H=layer(n,m);D=m*m;V=len(K);rng=np.random.default_rng(seed)
    chol=np.linalg.cholesky(np.linalg.inv(K));face=np.r_[np.arange(D),np.arange(n*D,V)]
    cuts=[max(1,n//4),n-1-max(1,n//4)];out={}
    def read(q,p,u,v,i):
        a=slice(i*D,(i+1)*D);b=slice((i+1)*D,(i+2)*D)
        return -((v[:,a]+v[:,b])*(q[:,b]-q[:,a])+(p[:,a]+p[:,b])*(u[:,b]-u[:,a])).sum(1)/(2*m)
    for _ in range(count//batch):
        q,p,*_=draw(rng,batch,chol,e);q=np.repeat(q[::2],2,axis=0);p=np.repeat(p[::2],2,axis=0)
        w=np.zeros_like(q);w[:,face]=np.repeat(rng.choice([-1.,1.],(batch,len(face))),2,axis=0)
        def init():return [q.copy(),p.copy(),0*w,w.copy()]+[0*w for _ in range(4)]
        # u,v are initial bath-momentum tangents. Extra four slots in the Hartree branch
        # are derivatives of the state and its tangent w.r.t. the force interpolation.
        states=[[init(),init(),init(),init()] for level in range(2)]
        vals=[0.,1.,.01,.02];steps=24*n
        def kick(z,h,lam):
            a,b,u,v,q1,p1,u1,v1=z
            chi=a**3-3*c*a;hp=3*(a*a-c)
            if lam==0:
                p1-=h*(q1@H+e*chi);v1-=h*(u1@H+e*hp*u)
            b-=h*(a@H+lam*e*chi);v-=h*(u@H+lam*e*hp*u)
        def step(z,h,lam,noise):
            a,b,u,v,q1,p1,u1,v1=z
            kick(z,h/2,lam)
            for x,y in [(a,b),(u,v)]+([(q1,p1),(u1,v1)] if lam==0 else []):x+=h/2*y
            b[:,face]=np.exp(-h)*b[:,face]+np.sqrt(-np.expm1(-2*h))*noise
            v[:,face]*=np.exp(-h)
            if lam==0:p1[:,face]*=np.exp(-h);v1[:,face]*=np.exp(-h)
            for x,y in [(a,b),(u,v)]+([(q1,p1),(u1,v1)] if lam==0 else []):x+=h/2*y
            kick(z,h/2,lam)
        for k in range(steps):
            noise1,noise2=rng.normal(size=(2,len(q),len(face)));h=n/steps;al=np.exp(-h/2)
            noise=(al*noise1+noise2)/np.sqrt(1+al**2)
            for zz,lam in zip(states[0],vals):step(zz,h,lam,noise)
            for zz,lam in zip(states[1],vals):step(zz,h/2,lam,noise1);step(zz,h/2,lam,noise2)
            if k+1 not in [steps//2,steps]:continue
            for lv,ss in enumerate(states):
                a,b,u,v,q1,p1,u1,v1=ss[0]
                def obs(z):return np.column_stack([read(*z[:4],i) for i in cuts]).reshape(batch,2,2)
                def prod(x,y):return (x[:,0,0]*y[:,1,1]+x[:,1,0]*y[:,0,1])/2
                hh,aa,pp,p2=map(obs,ss)
                dd=np.column_stack([read(q1,p1,u,v,i)+read(a,b,u1,v1,i) for i in cuts]).reshape(batch,2,2)
                val=prod(aa,aa);base=prod(hh,hh);ins=prod(hh,dd)+prod(dd,hh)
                fd=(-3*base+4*prod(pp,pp)-prod(p2,p2))/.02
                key=(k+1,lv);out.setdefault(key,[]).append(np.c_[base,val,val-base,ins,val-base-ins,fd-ins])
    rows=[]
    for (k,lv),buf in sorted(out.items()):
        v=np.concatenate(buf)
        rows.append(dict(t=k/24,dt=1/(24*2**lv),mean=v.mean(0).tolist(),se=(v.std(0,ddof=1)/np.sqrt(count)).tolist()))
    return dict(n=n,M=m,seed=seed,epsilon=e,cuts=cuts,independent_pairs=count,columns=['hartree','actual','difference','first','remainder','finite_difference_minus_first'],rows=rows)

if __name__=='__main__':
    print(json.dumps(dict(jets=jets(7,3,11317),plates=[response(n,m,113000+n) for n,m in [(4,3),(6,4)]],holdout=response(4,3,213004,count=576)),indent=2))
