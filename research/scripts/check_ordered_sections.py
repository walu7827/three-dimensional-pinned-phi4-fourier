"""R114. Two successive exponential flights of opposite direction on original 3D slabs."""
import json
import numpy as np
from check_reverse import draw
from check_section_response import layer

def run(n,m,rate,seed,count=384,batch=24):
    K,ep,c,H=layer(n,m);V=len(K);D=m*m
    chol=np.linalg.cholesky(np.linalg.inv(K));rng=np.random.default_rng(seed)
    face=np.r_[np.arange(D),np.arange(n*D,V)]
    def signal(q,p):
        # Odd current, averaged over the central band of axial cuts.
        out=0.
        indices=range(max(1,n//4),n-max(1,n//4))
        for i in indices:
            a=slice(i*D,(i+1)*D);b=slice((i+1)*D,(i+2)*D)
            out-=np.sqrt(n)/(2*m*len(indices))*((p[:,a]+p[:,b])*(q[:,b]-q[:,a])).sum(1)
        return out
    def advance(st,h,xi,true):
        q,p,_,_=st
        if true:
            p-=h/2*(q@K+ep*q**3);q+=h/2*p
            p[:,face]=np.exp(-h)*p[:,face]+np.sqrt(-np.expm1(-2*h))*xi
            q+=h/2*p;p-=h/2*(q@K+ep*q**3)
        else:
            a,b=st[2:]
            b-=h/2*(a@H+ep*(q**3-3*c*q));p-=h/2*(q@H);q+=h/2*p;a+=h/2*b
            p[:,face]=np.exp(-h)*p[:,face]+np.sqrt(-np.expm1(-2*h))*xi
            b[:,face]*=np.exp(-h);q+=h/2*p;a+=h/2*b
            b-=h/2*(a@H+ep*(q**3-3*c*q));p-=h/2*(q@H)
    samples=[[],[]];duration=[]
    for _ in range(count//batch):
        q,p,*_=draw(rng,batch,chol,ep);q=q[::2];p=p[::2]
        src=-np.sqrt(n)/(2*m)*(np.sum(p[:,:D]**2,axis=1)-np.sum(p[:,-D:]**2,axis=1))
        states=[[[[q.copy(),p.copy(),0*q,0*p] for tru in (0,1)] for way in (0,1)] for lev in (0,1)]
        times=rng.exponential(n/rate,(2,batch,1));duration.extend(times.ravel())
        for stage,ts in enumerate(times):
            for level in states:
                for way,branches in enumerate(level):
                    if way==stage: # reverse the selected flight, at both ends
                        for z in branches:z[1]*=-1;z[3]*=-1
            for k in range(int(np.ceil(16*ts.max()))):
                h=np.clip(ts-k/16,0,1/16);a,b=rng.normal(size=(2,batch,len(face)));al=np.exp(-h/2)
                coarse=(al*a+b)/np.sqrt(1+al**2)
                for way in (0,1):
                    for tru in (0,1):
                        advance(states[0][way][tru],h,coarse,tru)
                        advance(states[1][way][tru],h/2,a,tru);advance(states[1][way][tru],h/2,b,tru)
            for level in states:
                for way,branches in enumerate(level):
                    if way==stage:
                        for z in branches:z[1]*=-1;z[3]*=-1
        for lev,level in enumerate(states):
            vals=[]
            for branches in level:
                qh,ph,a,b=branches[0];qt,pt=branches[1][:2]
                vals.append(np.c_[signal(qh,ph),signal(qt,pt),signal(a,ph)+signal(qh,b)]*src[:,None])
            # way 0 runs backwards then forwards. It reads C* C in the observable convention.
            hh,tt,dd=(vals[0]-vals[1]).T
            samples[lev].append(np.c_[hh,tt,tt-hh,dd,tt-hh-dd])
    ans=[]
    for lev,row in enumerate(samples):
        v=np.concatenate(row);ans.append(dict(dt=1/(16*2**lev),mean=v.mean(0).tolist(),se=(v.std(0,ddof=1)/np.sqrt(count)).tolist()))
    return dict(n=n,M=m,rate=rate,seed=seed,paths=count,duration_max=max(duration),columns=['harmonic','true','difference','first_force','remainder'],rows=ans)
if __name__=='__main__':
    print(json.dumps([run(n,m,r,114000+100*n+r) for n,m,r in [(4,3,1),(4,3,2),(6,3,1),(6,3,2)]],indent=2))
