"""Hartree layer spectrum and iid samples of transverse-conserving normal-mode
quartets. Check phase multiplicities, and compute exact finite angular ranks."""
import json,itertools
import numpy as np
from check_angular_frequency_paths import bits,b4,decompose
sign=np.array([[1,*t] for t in itertools.product([-1,1],repeat=3)])
def board(n,M):
    N=n+1;e=n**-.5;L=np.diff(np.eye(N),axis=0);L=L.T@L
    d=2*np.pi*np.arange(M)/M;mu=5-2*np.cos(d[:,None])-2*np.cos(d)
    g,cnt=np.unique(np.round(mu,12),return_counts=True);cnt=cnt/(M*M);c=np.full(N,.18)
    for j in range(100):
        s,U=np.linalg.eigh(L+np.diag(3*e*c))
        f=(U**2)@np.sum(cnt[None,:]/(s[:,None]+g[None,:]),axis=1)
        if np.max(abs(f-c))<1e-13:break
        c=(c+f)/2
    assert np.max(abs(f-c))<1e-13
    return np.sqrt(mu[:,:,None]+s),j
def count(n,M,seed,S=256000):
    w,j=board(n,M);rng=np.random.default_rng(seed);rec=[]
    k=rng.integers(0,M,size=(S,3,2));k=np.concatenate([k,(-k.sum(1)%M)[:,None,:]],axis=1)
    ax=rng.integers(0,n+1,size=(S,4));v=w[k[:,:,0],k[:,:,1],ax];ph=abs(v@sign.T)
    v=np.sort(v,axis=1)
    for width in [.12,.06,.03,.015]:
        mult=(ph<=width).sum(1)
        paired=(v[:,1]-v[:,0]<=width)&(v[:,3]-v[:,2]<=width)
        assert not np.any((mult>=2)&~paired)
        p=float(np.mean(mult>=2))
        rec.append(dict(width=width,single=float(np.mean(mult==1)),multiple=p,SE=(p*(1-p)/S)**.5,
                        at_least_one=float(np.mean(mult>0)),paired=float(paired.mean())))
    return dict(n=n,M=M,seed=seed,quartets=S,iteration=j,records=rec)
def ranks():
    out=[]
    for w in ([1,1.3,1.71,2.02],[1.12,1.13,2.18,2.19],[1.31,1.32,1.33,1.34],[1,1,1,3]):
        v=np.array(w,dtype=float);S=sign[abs(sign@v)<=.06];blocks=[]
        for (i,j,k,l) in [(0,1,2,3),(0,2,1,3),(0,3,1,2)]:
            z=-(S[:,j]/v[i]-S[:,i]/v[j])*(S[:,l]/v[k]-S[:,k]/v[l])/4
            m=S.prod(1)/4
            blocks.append(z-m*(m@z)/(m@m) if len(S) else z)
        B=np.array(blocks).T
        rank=int(np.linalg.matrix_rank(B,tol=1e-11)) if len(S) else 0
        a,c,r,h,m=decompose(v,.06)
        assert m==len(S) and abs(np.linalg.norm(r)-np.sqrt(2)*np.linalg.norm(B[:,0]))<1e-10
        out.append(dict(frequencies=w,phase_pairs=m,angular_rank_after_all_p=rank,
                        first_angular_unmatched=float(np.linalg.norm(r))))
    return out
if __name__=='__main__':
    print(json.dumps(dict(algebra=ranks(),boards=[count(n,m,146000+n) for n,m in [(12,12),(25,24),(48,48)]]),indent=2))
