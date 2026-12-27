"""Original nonlinear Gibbs slab with both Langevin faces. Conditional on an
independent estimate of its covariance, measure the proposed position square,
its endpoint and heat on shared paths. No extrapolation in slab size."""
import json
import numpy as np
from check_reverse import stiffness,draw

def run(n,M,seed,count=2048,training=16384):
    N=(n+1)*M*M;d=M*M;e=n**-.5;I=np.eye(N);Z=I*0;K0=stiffness(n,M)
    sg=np.zeros(N);sg[:d]=1;sg[-d:]=-1;F=np.flatnonzero(sg);eta=sg[F]
    rng=np.random.default_rng(seed);chol=np.linalg.cholesky(np.linalg.inv(K0));cells=np.arange(N).reshape(n+1,M,M)
    def train(draws):
        cv=0*I
        for _ in range(draws//128):
            q=draw(rng,128,chol,e)[0][::2];cv+=q.T@q/draws
        cv0=cv.copy();cv=0*I
        for i in range(M):
            for j in range(M):
                for refl in (1,-1):
                    for rx in (1,-1):
                        for ry in (1,-1):
                            ix=np.roll(cells[::refl,::rx,::ry],(i,j),(1,2)).ravel()
                            cv+=cv0[np.ix_(ix,ix)]/(8*d)
        K=np.linalg.inv(cv);A=np.block([[Z,I],[-K,-np.diag(abs(sg))]])
        lam,V=np.linalg.eig(A);W=np.linalg.inv(V)
        B=np.block([[Z,Z],[Z,np.diag(sg)/M]])
        X=(W.T@(-(V.T@B@V)/(lam[:,None]+lam))@W).real
        L=X[N:,:N];P=X[N:,N:]
        assert np.max(abs(A.T@X+X@A+B))<2e-9 and np.max(abs(K@L+L.T@K))<3e-9
        G=.5-np.sum(P.diagonal()*sg)/(2*M)
        return (K0-K,L,P,float(G))
    fits=[train(training),train(training)];values=[];h=1/32;t=2*n
    def obs(q,p,fit):
        dk,L,P,G=fit;res=q@dk+e*q**3
        l=q@L.T;return (p*l).sum(1), (res*l).sum(1), ((p@P)*res).sum(1)
    for _ in range(count//64):
        q,p=draw(rng,64,chol,e)[:2];q=q[::2];p=p[::2]
        states=[(q.copy(),p.copy()),(q.copy(),p.copy())]
        samples=np.zeros((2,2,2,64,6));vals=np.zeros((2,2,2,64));heat=np.zeros((2,64))
        prev=[[obs(q,p,a) for a in fits] for _ in states];init=[a[0].copy() for a in prev[0]]
        for j in range(t*16):
            z1=rng.standard_normal((64,len(F)));z2=rng.standard_normal(z1.shape)
            zc=(np.exp(-h)*z1+z2)/np.sqrt(1+np.exp(-2*h))
            for k,noises in enumerate(((z1,z2),(zc,))):
                q,p=states[k];dt=h*(k+1)
                for noise in noises:
                    p-=dt/2*(q@K0+e*q**3);q+=dt/2*p
                    bef=p[:,F].copy();p[:,F]=np.exp(-dt)*bef+np.sqrt(-np.expm1(-2*dt))*noise
                    heat[k]+=(p[:,F]**2-bef**2)@eta/(4*M)
                    q+=dt/2*p;p-=dt/2*(q@K0+e*q**3)
                    for f,a in enumerate(fits):
                        o=obs(q,p,a);vals[k,f]+=dt/2*(np.array(o[1:])+prev[k][f][1:]);prev[k][f]=o
                if (j+1) in (n*16,2*n*16):
                    m=(j+1)//(n*16)-1;T=(m+1)*n
                    for f,a in enumerate(fits):
                        end=prev[k][f][0]-init[f];pos,kin=vals[k,f];square=(pos+end)**2/(2*T);v=heat[k]**2/(2*T)
                        samples[k,f,m]=np.array([v,square,v+square-a[-1],pos**2/(2*T),kin**2/(2*T),end*pos/T]).T
        values.append(samples)
    v=np.concatenate(values,axis=3)
    def stats(x):
        return dict(mean=x.mean(axis=-2).tolist(),se=(x.std(axis=-2,ddof=1)/np.sqrt(count)).tolist())
    return dict(n=n,M=M,seed=seed,independent_paths=count,independent_draws_per_fit=training,
                matched_dc=[a[-1] for a in fits],times=[n,2*n],steps=[h,2*h],
                columns=['heat','position_plus_endpoint_square','heat_plus_square_minus_matched_dc','position_square','kinetic_square','position_endpoint_cross'],
                fine_fit1=stats(v[0,0]),paired_coarse_minus_fine=stats(v[1,0]-v[0,0]),paired_fit2_minus_fit1=stats(v[0,1]-v[0,0]))
if __name__=='__main__':print(json.dumps([run(3,2,137032),run(5,3,137053)],indent=2))
