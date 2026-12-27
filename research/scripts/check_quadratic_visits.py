"""R109. Measure one and two intermediate projections on all true symmetric quadratics in original slabs."""
import json
import numpy as np
from check_interior_heat import reference
from check_last_force import nonlinear_stream
from check_reverse import draw
from check_return_time import window


class Basis:
    def __init__(self,n,m):
        self.n=n;self.m=m;N=n+1
        self.T=np.cos(np.pi*np.arange(N)[:,None]*(.5+np.arange(N))/N)*np.sqrt(2/N)
        self.T[0]/=np.sqrt(2)
        self.blocks=[]
        for a in range(m//2+1):
            for b in range(m//2+1):
                orb=sorted({(s*a%m,t*b%m) for s in (1,-1) for t in (1,-1)})
                self.blocks.append(tuple(np.array(orb).T))
        pair=[(i,j) for i in range(N) for j in range(i+1,N) if (i+j)%2]
        self.pairs=np.array(pair).T;self.parity=np.tile(np.repeat([1.,-1.,-1.,1.],len(pair)),len(self.blocks))
    def __call__(self,q,p):
        B=len(q);N=self.n+1;m=self.m;i,j=self.pairs
        X=np.stack((q,p)).reshape(2,B,N,m,m)
        X=np.fft.fft2(np.einsum('al,tblxy->tbaxy',self.T,X),axes=(-1,-2),norm='ortho')
        out=[]
        for a,b in self.blocks:
            # advanced indexing first would put the orbit in front; use an explicit flattened gather.
            v=X.reshape(2,B,N,m*m)[:,:,:,a*m+b]
            for s,t in ((0,0),(0,1),(1,0),(1,1)):
                out.append((v[s][:,i,:].conj()*v[t][:,j,:]).sum(axis=-1).real)
        return np.concatenate(out,axis=1)


def run(n,m,seed,groups=12,batch=48,gram_batch=768):
    eps=n**-.5;K,Kh,c,A,C,defect=reference(n,m,eps);D=m*m;V=len(K)
    rng=np.random.default_rng(seed);chol=np.linalg.cholesky(np.linalg.inv(K));F=Basis(n,m)
    p=F.parity;ds=n*np.array([1.,2.]);base=n/96;ks=[nonlinear_stream(n,m,eps,h) for h in (base,2*base)]
    records=[];ledger=0.
    for g in range(groups):
        G=np.zeros((len(p),len(p)))
        for _ in range(gram_batch//96):
            q,v,*_=draw(rng,96,chol,eps);f=F(q[::2],v[::2]);G+=f.T@f
        G/=gram_batch;G*=((p[:,None]*p)>0)
        aa=[];KK=None
        for role in range(3):
            q,v,*_=draw(rng,batch,chol,eps);q0=q[::2];v0=v[::2];f=F(q0,v0)
            # Endpoint moments and lag matrix use three independent trajectory ensembles.
            stop=round((13/6 if role<2 else 1/3)*max(ds)/base)
            raw=rng.normal(size=(stop//2,2,batch,2*D));amps=[];lag=[]
            for l,(_,ix,step,E) in enumerate(ks):
                h=base*(l+1);q=q0.copy();v=v0.copy();bath=np.zeros(batch)
                y=np.zeros((batch,2,2));kmat=np.zeros((2,len(p),len(p)))
                for j in range(stop//(l+1)):
                    xi=raw[j//2,j%2] if l==0 else raw[j].sum(axis=0)/np.sqrt(2)
                    qq,vv,phi,out=step(q,v,xi);bath+=((xi*xi-out*out)/2).sum(axis=1)
                    if role<2:
                        qm=(q+qq)/2;xm=np.c_[qm,(v+vv)/2]
                        z=(-2*eps/m)*((phi-3*c*qm)*(xm@C[:,V:])).sum(axis=1)
                        a=(j+.5)*h/ds[:,None]+.5-np.array([1/3,2/3])[None,:]
                        y+=z[:,None,None]*((h/np.sqrt(ds))[:,None]*window(a))[None,:,:]
                    elif j+1 in (round(ds[0]/(3*h)),round(ds[1]/(3*h))):
                        k=int(j+1==round(ds[1]/(3*h)));kmat[k]=f.T@F(qq,vv)/batch
                    q,v=qq,vv
                ledger=max(ledger,float(max(abs(E(q,v)-E(q0,v0)-bath))))
                amps.append(np.einsum('bi,bks->ksi',f,y)/batch);lag.append(kmat)
            if role<2:aa.append(np.array(amps))
            else:KK=np.array(lag)
        records.append((G,*aa,KK))
    assert ledger<1e-8
    def evaluate(keep):
        G,a,b,k=[np.mean([rec[j] for i,rec in enumerate(records) if i!=keep],axis=0) for j in range(4)]
        ch=np.linalg.cholesky(G)
        def whiten(x):return np.linalg.solve(ch,x.reshape(-1,len(p)).T).T.reshape(x.shape)
        a=whiten(a);b=whiten(b);W=np.linalg.inv(ch)
        k=W@k@W.T;left=a[:,:,0]*p;right=b[:,:,0]*p
        first=((left*b[:,:,1]+right*a[:,:,1]).sum(axis=-1))/2
        both=(np.einsum('lki,lkij,lkj->lk',left,k,b[:,:,0])+np.einsum('lki,lkij,lkj->lk',right,k,a[:,:,0]))/2
        ep=(a[:,:,0]*b[:,:,0])[:,:,(p==1)].sum(axis=-1)
        op=(a[:,:,0]*b[:,:,0])[:,:,(p==-1)].sum(axis=-1)
        return np.stack((first,both,2*first-both,ep,op),axis=-1)
    v=evaluate(-1);jk=np.array([evaluate(i) for i in range(groups)])
    def rows(a,x):
        se=np.sqrt((groups-1)/groups*((x-x.mean(axis=0))**2).sum(axis=0))
        return np.stack((a,se),axis=-1).tolist()
    return dict(n=n,M=m,seed=seed,independent_paths_per_role=groups*batch,independent_gram_states=groups*gram_batch,
                jackknife_groups=groups,quadratic_dimension=len(p),first_law_defect=ledger,
                gram_condition=float(np.linalg.cond(np.mean([r[0] for r in records],axis=0))),
                fine_step=base,coarse_step=2*base,windows=ds.tolist(),fine=rows(v[0],jk[:,0]),fine_minus_coarse=rows(v[0]-v[1],jk[:,0]-jk[:,1]))


if __name__=='__main__':
    print(json.dumps(dict(fields=['one_cut_signed','intersection_of_two_cuts_signed','removed_by_both_cuts_signed',
        'first_offset_even_projection_squared','first_offset_odd_projection_squared'],
        uncertainty='one delete-group jackknife SE including independent fitted Gram, two endpoint ensembles and lag ensemble; no extrapolation of finite Gram bias',
        slabs=[run(3,3,10903),run(5,3,10905)]),indent=2))
