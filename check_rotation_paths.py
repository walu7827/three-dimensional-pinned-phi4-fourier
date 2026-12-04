"""Real 3D Gibbs starts and original baths. Measure the quartic stress at
crossing times and verify the conservative rotation balance with paired steps."""
import json
import numpy as np
from check_section_response import layer
from check_reverse import draw
def run(n,M,seed,count=4096):
    K,e,_,_=layer(n,M);N=len(K);D=M*M;I=np.r_[np.arange(D),np.arange(N-D,N)]
    eta=np.repeat([1.,-1.],D);J=I+eta.astype(int)*D
    # Antisymmetric matrix for two mirrored faces and adjacent interior layers.
    om=0*K.copy();om[I,J]=eta/M;om[J,I]=-eta/M
    comm=om@K-K@om;chol=np.linalg.cholesky(np.linalg.inv(K));rg=np.random.default_rng(seed);samples=[]
    tr=4096;train=draw(rg,tr,chol,e)[0][::2]
    # Enforce the known transverse and longitudinal symmetries on the variance estimate.
    v=(train**2).reshape(tr,n+1,D).mean((0,2));v=np.repeat((v+v[::-1])/2,D)
    def obs(q,p):
        sq=q*q;F=q@K+e*q*sq
        f=((p@om)*F).sum(1)
        raw=-3*e*((p@om)*p*sq).sum(1)
        centered=raw+3*e*((p@om)*p*v).sum(1)
        total=-.5*(p*(p@comm)).sum(1)+raw
        return f,total,centered
    for _ in range(count//64):
        q,p,*_=draw(rg,64,chol,e);q=q[::2];p=p[::2]
        b0=((p[:,I]**2-1)@eta)/(2*M)
        st=[(q.copy(),p.copy()),(q.copy(),p.copy())];f0=obs(q,p)[0];h=1/32;t=2*n
        bal=np.zeros((2,64));paired=bal.copy();cross=bal.copy()
        prev=[obs(q,p),obs(q,p)]
        for j in range(t*32//2):
            z1=rg.standard_normal((64,len(I)));z2=rg.standard_normal(z1.shape);a=np.exp(-h);zc=(a*z1+z2)/np.sqrt(1+a*a)
            for k,steps in enumerate([(z1,z2),(zc,)]):
                dt=(k+1)*h
                for m,z in enumerate(steps):
                    u=2*j*h+m*dt;q,p=st[k]
                    p-=dt/2*(q@K+e*q**3);q+=dt/2*p;old=p[:,I].copy()
                    p[:,I]=np.exp(-dt)*old+np.sqrt(-np.expm1(-2*dt))*z
                    bath=((p[:,I]-old)*((q@K+e*q**3)@om[I].T)).sum(1)
                    q+=dt/2*p;p-=dt/2*(q@K+e*q**3)
                    val=obs(q,p)
                    bal[k]+=dt/2*(val[1]+prev[k][1])-bath
                    paired[k]+=b0*dt/2*((1-u/t)*prev[k][2]+(1-(u+dt)/t)*val[2])
                    if abs(u+dt-n)<1e-10:cross[k]=val[0]-f0+bal[k]
                    prev[k]=val
        err=np.stack([prev[k][0]-f0+bal[k] for k in (0,1)])
        samples.append(np.stack([paired,err,cross]))
    x=np.concatenate(samples,axis=2)
    stat=lambda v:dict(mean=float(v.mean()),se=float(v.std(ddof=1)/np.sqrt(count)))
    return dict(n=n,M=M,epsilon=e,independent=count,independent_variance_training=tr,seed=seed,steps=[h,2*h],
        triangle_2n=[stat(v) for v in x[0]],paired_difference=stat(x[0,1]-x[0,0]),
        balance_rms_n=[float(np.mean(v*v)**.5) for v in x[2]],balance_rms_2n=[float(np.mean(v*v)**.5) for v in x[1]])
if __name__=='__main__':print(json.dumps([run(3,2,120135),run(5,3,150135)],indent=2))
