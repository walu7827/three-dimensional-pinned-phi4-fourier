"""Stationary true slab and conditionally independent layer replacements.
One consumed shell momentum, three deep spectators. Exact conditional rejection."""
import json
import numpy as np
from check_reverse import draw
from check_section_response import layer

def run(n,m,dep,width,seed,N=512):
    K,e,c,H=layer(n,m);D=m*m;l=n+1;L=l*D;chol=np.linalg.cholesky(np.linalg.inv(K));ix=np.arange(L).reshape(l,D)
    a,ar=ix[dep],ix[n-dep];j,jr=ix[width+1],ix[n-width-1];bath=np.r_[ix[0],ix[-1]];I=np.r_[ix[:width+1].ravel(),ix[-width-1:].ravel()];O=np.setdiff1d(np.arange(L),I)
    sk=K[np.ix_(I,I)];M=-np.linalg.solve(sk,K[np.ix_(I,O)]).T;C=np.linalg.cholesky(np.linalg.inv(sk))
    def samp(r,k):
        q,p,*_=draw(r,k,chol,e);return q[::2],p[::2]
    def copy(r,q):
        out=q.copy();mu=q[:,O]@M;todo=np.arange(len(q))
        while len(todo):
            v=mu[todo]+r.normal(size=(len(todo),len(I)))@C.T
            ok=np.log(r.random(len(todo)))<-e*(v**4).sum(1)/4;out[np.ix_(todo[ok],I)]=v[ok];todo=todo[~ok]
        return out
    def coeff(sd):
        rr=np.random.default_rng(sd);F=[];X=[]
        for _ in range(32):
            q,_=samp(rr,64);qq=q.reshape(-1,l,m,m)
            for zz in (qq,qq[:,::-1]):
                ft=np.fft.fft2(zz,axes=(2,3),norm='ortho').reshape(-1,l,D)
                val=np.fft.fft2(zz[:,dep]**3,axes=(1,2),norm='ortho').reshape(-1,D)
                F.append(np.einsum('bnk,bsk->kns',ft.conj(),ft));X.append(np.einsum('bnk,bk->kn',ft.conj(),val))
        return np.linalg.solve(sum(F),sum(X)[...,None]).squeeze(-1)
    fit1,fit2=coeff(seed+1),coeff(seed+2);rf=np.random.default_rng(seed)
    def src(q,p,fit):
        x=q.reshape(-1,l,m,m);h=p**3-3*p
        def part(xx,ii,jj):
            ft=np.fft.fft2(xx,axes=(2,3),norm='ortho').reshape(-1,l,D)
            y=np.einsum('bnk,kn->bk',ft,fit).reshape(-1,m,m)
            return (h[:,jj]*(q[:,ii]**3-np.fft.ifft2(y,axes=(1,2),norm='ortho').real.reshape(-1,D))).sum(1)
        return e*(part(x,a,j)-part(x[:,::-1],ar,jr))/(m*np.sqrt(12))
    def heat(p):return ((p[:,ix[0]]**2-p[:,ix[-1]]**2).sum(1))/(2*m)
    def step(q,p,h,z,s):
        force=lambda q:q@H+s*e*(q**3-3*c*q)
        p-=h/2*force(q);q+=h*p/2;p[:,bath]=np.exp(-h)*p[:,bath]+np.sqrt(-np.expm1(-2*h))*z;q+=h*p/2;p-=h/2*force(q)
    clocks=n*np.array([.5,1.,2.]);dt=1/32;dec=np.exp(-dt)
    batches=[];fits=[];stat=[]
    for _ in range(N//16):
        q,p=samp(rf,16);qs=copy(rf,q);zs=[np.stack([src(y,p,ff) for y in (q,qs)],axis=1) for ff in (fit1,fit2)]
        ss=sum(zs)/2;stat.append(np.c_[ss[:,0]**2,ss[:,0]*ss[:,1],.5*(ss[:,0]-ss[:,1])**2])
        noise=rf.normal(size=(2*n*32,16,len(bath)));coarse=(dec*noise[::2]+noise[1::2])/np.sqrt(1+dec**2)
        outs=[]
        for h,innov in ((dt*2,coarse),(dt,noise)):
            states=[(q.copy(),p.copy()) for _ in range(2)];acc=np.zeros((16,3));old=0.
            for i,z in enumerate(innov):
                for s,(x,v) in enumerate(states):step(x,v,h,z,s)
                now=heat(states[1][1])-heat(states[0][1])
                acc+=h/2*(old*np.maximum(1-i*h/clocks,0)[:,None]+now*np.maximum(1-(i+1)*h/clocks,0)[:,None]).T;old=now
            outs.append(acc[:,:,None]*np.c_[ss,ss[:,0]-ss[:,1]][:,None,:])
        batches.append(np.stack(outs,axis=1));fits.append(acc[:,:,None]*(zs[0]-zs[1])[:,None,:])
    a=np.concatenate(batches);v=np.concatenate(stat);f=np.concatenate(fits);se=lambda x:x.std(0,ddof=1)/np.sqrt(len(x))
    return dict(n=n,M=m,birth_depth=dep,shell_depth=width,seed=seed,N=N,training_per_fit=2048,
                horizons=clocks.tolist(),columns=['full','conditional_copy','centered'],fine=a[:,1].mean(0).tolist(),fine_se=se(a[:,1]).tolist(),
                step_difference=(a[:,1]-a[:,0]).mean(0).tolist(),fit_difference=f.mean(0).tolist(),
                static_full_copy_centered=v.mean(0).tolist(),static_se=se(v).tolist())
if __name__=='__main__':print(json.dumps([run(5,3,0,0,130530),run(6,3,0,1,130631),run(7,4,1,1,130741)],indent=2))
