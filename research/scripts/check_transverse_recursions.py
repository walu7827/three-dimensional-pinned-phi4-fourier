"""R115. Mark equal/opposite transverse momenta at a true quadratic-to-fourth vertex.
Original Gibbs rejection draws, separate regression/validation ensembles, original
three-dimensional bath trajectories with coupled timesteps. Only NumPy required.
"""
import json
import numpy as np
from check_reverse import stiffness,draw

def incidence(m):
    D=m*m; x=np.arange(D)//m;y=np.arange(D)%m
    a,b=np.indices((D,D));a=a.ravel();b=b.ravel()
    neg=(-x%m)*m+(-y%m);sets=[]
    for k in range(D):
        c=((x[k]-x[a]-x[b])%m)*m+(y[k]-y[a]-y[b])%m
        labels=[a,b,c,neg[k]*np.ones_like(c)]
        eq=lambda u,v: (u==v)|(u==neg[v])
        masks=[np.logical_or.reduce([eq(labels[i],labels[j]) for i in range(4) for j in range(i)]),
               np.logical_and.reduce([eq(z,neg[k]) for z in labels[:3]])]
        sets.append([(a[mask],b[mask],c[mask]) for mask in masks])
    return sets

def counts(m):
    sets=incidence(m);D=m*m
    c=np.array([[len(i[0]) for i in u] for u in sets]);assert c[:,0].max()<=9*D and c[:,1].max()<=4
    return dict(M=m,per_spectator_min=c.min(0).tolist(),per_spectator_max=c.max(0).tolist(),
                single_vertex_fraction=(c.mean(0)/D**2).tolist())

def board(n,m,seed,train=512,test=384):
    rng=np.random.default_rng(seed);D=m*m;N=n+1;V=D*N;e=n**-.5;tab=incidence(m)
    K=stiffness(n,m);chol=np.linalg.cholesky(np.linalg.inv(K));face=np.r_[0:D,n*D:V]
    w=np.linspace(-1,1,N);w=w/np.linalg.norm(w)
    def four(z):
        return np.fft.fft2(z.reshape(-1,N,m,m),axes=(-2,-1),norm='ortho').reshape(-1,N,D)
    def features(q):
        f=four(q);out=np.empty((3,*f.shape),complex);out[0]=four(q**3)
        for k,types in enumerate(tab):
            for j,(a,b,c) in enumerate(types,1):
                out[j,:,:,k]=(f[:,:,a]*f[:,:,b]*f[:,:,c]).sum(-1)/D
        return f,out
    def initial(k):
        q,p,*_=draw(rng,k,chol,e)
        return q[::2],p[::2]
    xx=np.zeros((D,N,N),complex);xy=np.zeros((3,D,N,N),complex)
    for _ in range(train//32):
        q,_=initial(32);f,g=features(q)
        xx+=np.einsum('blk,bjk->klj',f.conj(),f)
        xy+=np.einsum('blk,cbjk->cklj',f.conj(),g)
    pred=np.linalg.solve(xx[None],xy)
    def obs(q,p):
        f,g=features(q);raw=g.copy()
        g-=np.einsum('blk,cklj->cbjk',f,pred)
        ph=four(p);z=np.einsum('cbjk,bjk,j->bc',g,ph.conj(),w).real/np.sqrt(D)
        norm2=np.einsum('cbjk,j->bc',abs(g)**2,w**2)/D
        raw2=np.einsum('cbjk,j->bc',abs(raw)**2,w**2)/D
        return z,norm2,raw2
    def step(st,h,xi):
        q,p=st;p-=h/2*(q@K+e*q**3);q+=h/2*p
        p[:,face]=np.exp(-h)*p[:,face]+np.sqrt(-np.expm1(-2*h))*xi
        q+=h/2*p;p-=h/2*(q@K+e*q**3)
    static=[];raws=[];cur=[[],[]];cross=[[],[]]
    for _ in range(test//24):
        q,p=initial(24);z,v,raw=obs(q,p);static.extend(v);raws.extend(raw)
        paths=[[q.copy(),p.copy()] for j in range(2)]
        for t in range(n*16):
            a,b=rng.normal(size=(2,24,2*D));decay=np.exp(-1/32)
            step(paths[0],1/16,(decay*a+b)/np.sqrt(1+decay**2))
            step(paths[1],1/32,a);step(paths[1],1/32,b)
        for level,path in enumerate(paths):
            qt,pt=path;last=obs(qt,pt)[0];cur[level].extend(z*last)
            qf=qt.reshape(-1,N,D);pf=pt.reshape(-1,N,D)
            # Two separated interior bands (for n=3 a single edge is used on each side).
            left=max(0,n//4);right=n-1-left
            jl=-.5*np.sqrt(n)/m*((qf[:,left+1]-qf[:,left])*(pf[:,left+1]+pf[:,left])).sum(1)
            jr=-.5*np.sqrt(n)/m*((qf[:,right+1]-qf[:,right])*(pf[:,right+1]+pf[:,right])).sum(1)
            cross[level].extend(z*((jl+jr)/2)[:,None])
    def stats(a):
        v=np.array(a);return dict(mean=v.mean(0).tolist(),se=(v.std(0,ddof=1)/np.sqrt(len(v))).tolist())
    return dict(n=n,M=m,epsilon=e,seed=seed,training=train,independent_test=test,t=n,
                sets=['all','any_pair','single_orbit'],force_divided_by_epsilon=True,
                raw_normsq=stats(raws),residual_normsq=stats(static),
                coarse_fine_same_force_lag=[stats(v) for v in cur],
                coarse_fine_interior_current_lag=[stats(v) for v in cross])

if __name__=='__main__':
    print(json.dumps(dict(counts=[counts(m) for m in (3,4,5,6,8,11,16)],
            actual=[board(n,m,11500+10*n+m) for n,m in [(3,3),(4,5),(5,6)]]),indent=2))
