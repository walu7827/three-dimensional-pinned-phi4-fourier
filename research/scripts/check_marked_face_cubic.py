"""One physical face, total transverse mode zero. Wick variances by exact
counting; nonlinear pure cubic projections estimated with held-out Gibbs draws."""
import json
import numpy as np
from check_section_response import layer
from check_reverse import draw
def test(n,M,seed,B=16384):
    K,e,_,H=layer(n,M);D=M*M;N=len(K);C=np.linalg.inv(H)
    grid=np.indices((M,M)).reshape(2,-1).T
    lam=np.fft.fft2(C[0,:D].reshape(M,M)).real.ravel();full=marked=0.;pairs=0
    for i,r in enumerate(grid):
        for j,s in enumerate(grid):
            a,b=(-r-s)%M;k=int(a*M+b)
            f=6/D**2*lam[i]*lam[j]*lam[k];full+=f
            if 0 in (i,j,k):marked+=f;pairs+=1
    assert pairs==3*D-2 and abs(full-6*np.sum(C[0,:D]**3))<1e-12
    rng=np.random.default_rng(seed);chol=np.linalg.cholesky(np.linalg.inv(K));records=[]
    for mode,cc in [('harmonic',np.linalg.cholesky(C)),('original',chol)]:
        X=[];Y=[]
        for i in range(2*B//256):
            if mode=='original':q=draw(rng,256,cc,e)[0][::2]
            else:q=rng.standard_normal((256,N))@cc.T
            a=q[:,:D];v=a.mean(1);m=M*(3*v*(a*a).mean(1)-2*v**3);u=M*(a**3).mean(1)
            X.append(q.reshape(256,n+1,D).mean(2)*M);Y.append(np.stack([m,u-m],axis=1))
        h=np.concatenate(X);y=np.concatenate(Y)
        z=y[B:]-h[B:]@np.linalg.lstsq(h[:B],y[:B],rcond=None)[0]
        stats=lambda a:dict(mean=float(a.mean()),se=float(a.std(ddof=1)/B**.5))
        records.append(dict(measure=mode,marked_variance=stats(z[:,0]**2),cross=stats(z[:,0]*z[:,1]),
                removed_from_both_ends=stats(z[:,0]**2+2*z[:,0]*z[:,1])))
    return dict(n=n,M=M,epsilon=e,seed=seed,train=B,holdout=B,marked_pairs=pairs,total_pairs=D**2,
        harmonic_exact_marked=float(marked),harmonic_exact_total=float(full),records=records)
if __name__=='__main__':print(json.dumps([test(3,2,210134),test(5,3,310134),test(6,4,410134)],indent=2))
