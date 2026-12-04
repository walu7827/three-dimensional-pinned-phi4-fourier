"""True nonlinear slab. An interior Hermite-three spectator probes the six-line
source, split into all versus distinct newborn transverse orbits."""
import json
import numpy as np
from check_reverse import draw
from check_section_response import layer
def run(n,m,depth,seed,count=384):
    K,eps,c,H=layer(n,m);N=n+1;D=m*m;sites=N*D;chol=np.linalg.cholesky(np.linalg.inv(K));face=np.r_[:D,n*D:sites];sg=np.array([1.,-1.])
    layers=np.array([depth,n-depth]);assert 0<depth<n/2
    probe=(layers[:,None]*D+np.arange(D)).ravel()
    k=np.arange(D)
    neg=(-(k//m)%m)*m+(-(k%m)%m)
    u,v,w=np.indices((D,D,D)).reshape(3,-1);pair=lambda x,y:(x==y)|(x==neg[y])
    keep=~(pair(u,v)|pair(v,w)|pair(u,w));u,v,w=u[keep],v[keep],w[keep]
    dest=((u//m+v//m+w//m)%m)*m+(u%m+v%m+w%m)%m;sort=np.argsort(dest);u,v,w,dest=[x[sort] for x in (u,v,w,dest)]
    start=np.r_[0,np.where(np.diff(dest))[0]+1];assert len(start)==D
    def pull(rng,b):
        q,p,*_=draw(rng,b,chol,eps);return q[::2],p[::2]
    def ft(q):
        return np.fft.fft2(q.reshape(-1,N,m,m),axes=(-2,-1),norm='ortho').reshape(-1,N,D)
    def targets(q):
        Q=ft(q);x=Q[:,layers];z=np.add.reduceat(x[:,:,u]*x[:,:,v]*x[:,:,w],start,axis=2)/D
        full=np.fft.fft2(q[:,probe].reshape(-1,2,m,m)**3,axes=(-2,-1),norm='ortho').reshape(-1,2,D)
        return Q,np.stack([full,z],axis=-1)
    def fit(sd):
        rng=np.random.default_rng(sd);G=np.zeros((D,N,N),complex);L=np.zeros((D,N,2),complex)
        for _ in range(32):
            q,p=pull(rng,32);Q,z=targets(q)
            for Q0,z0 in [(Q,z[:,0]),(Q[:,::-1],z[:,1])]:
                G+=np.einsum('bik,bjk->kij',Q0.conj(),Q0);L+=np.einsum('bik,bkt->kit',Q0.conj(),z0)
        return np.linalg.solve(G,L)
    fits=[fit(seed+1),fit(seed+2)];rng=np.random.default_rng(seed)
    def source(q,p,W):
        Q,z=targets(q);q0=[]
        for part,X in enumerate([Q,Q[:,::-1]]):
            r=z[:,part]-np.einsum('bnk,knt->bkt',X,W)
            q0.append(np.fft.ifft2(r.reshape(-1,m,m,2),axes=(1,2),norm='ortho').real.reshape(-1,D,2))
        y=np.stack(q0,axis=1);pp=p[:,probe].reshape(-1,2,D)
        actual=4*eps/(m*np.sqrt(48))*np.einsum('bfd,bfdt,f->bt',pp**3-3*pp,y,sg)
        # integrate p analytically for the static norm
        second=2*eps**2/D*np.sum(y*y,axis=(1,2))
        return actual,second
    def b(p):return (p[:,:D]**2-p[:,-D:]**2).sum(1)/(2*m)
    def step(q,p,h,z,lam):
        force=lambda q:q@H+lam*eps*(q**3-3*c*q)
        p-=h/2*force(q);q+=h*p/2;p[:,face]=np.exp(-h)*p[:,face]+np.sqrt(-np.expm1(-2*h))*z;q+=h*p/2;p-=h/2*force(q)
    rows=[];stat=[];fd=[];dt=1/32;dec=np.exp(-dt);span=2*n; clocks=np.array([n/2,n,2*n])
    for _ in range(count//16):
        q,p=pull(rng,16);y,s=source(q,p,fits[0]);y2,s2=source(q,p,fits[1]);stat.append((s+s2)/2)
        noise=rng.normal(size=(span*32,16,len(face)));coarse=(dec*noise[::2]+noise[1::2])/np.sqrt(1+dec**2);vals=[]
        for h,innov in [(dt*2,coarse),(dt,noise)]:
            tri=np.zeros((len(q),len(clocks)));states=[(q.copy(),p.copy()) for _ in range(2)];old=0.
            for j,z in enumerate(innov):
                for lam,(x,vv) in enumerate(states):step(x,vv,h,z,lam)
                now=b(states[1][1])-b(states[0][1])
                tri+=h/2*(old*np.maximum(1-j*h/clocks,0)[:,None]+now*np.maximum(1-(j+1)*h/clocks,0)[:,None]).T
                old=now
            vals.append(tri)
        rows.append(np.stack([z[:,:,None]*(y+y2)[:,None,:]/2 for z in vals],axis=1))
        fd.append(vals[-1][:,:,None]*(y-y2)[:,None,:])
    a=np.concatenate(rows);s=np.concatenate(stat);f=np.concatenate(fd)
    return dict(n=n,M=m,depth=depth,seed=seed,training_per_fit=1024,independent_validation=count,times=clocks.tolist(),
                distinct_triple_fraction=len(u)/D**3,source_mean_square=s.mean(0).tolist(),
                static_distinct_source_fraction=s[:,1].mean()/s[:,0].mean(),
                heat_correlations_coarse_fine=a.mean(0).tolist(),fine_se=(a[:,1].std(0,ddof=1)/np.sqrt(count)).tolist(),
                fine_minus_coarse=(a[:,1]-a[:,0]).mean(0).tolist(),fit1_minus_fit2=f.mean(0).tolist())
if __name__=='__main__':print(json.dumps([run(4,3,1,129431),run(5,4,1,129541),run(6,4,2,129642)],indent=2))
