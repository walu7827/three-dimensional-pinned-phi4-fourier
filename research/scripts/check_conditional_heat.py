"""R104 finite-time, original 3D Langevin slabs. Run with single-thread BLAS."""
import json
import numpy as np
from check_last_force import nonlinear_stream
from check_reverse import draw, stiffness


def stats(x):
    return [float(x.mean()), float(x.std(ddof=1)/np.sqrt(len(x)))]


def matrices(n,m,rng):
    layer=np.repeat(np.arange(n+1),m*m)
    x=np.tile(np.repeat(np.arange(m),m),n+1)
    y=np.tile(np.arange(m),(n+1)*m)
    dx=(x[:,None]-x)%m;dy=(y[:,None]-y)%m
    dz=layer[:,None]-layer
    t=rng.normal(size=(n-1,m,m));t[0]=0
    t=(t+t[:,(-np.arange(m))%m,:])/2
    t=(t+t[:,:,(-np.arange(m))%m])/2
    T=np.zeros_like(dz,dtype=float)
    for i in range(1,n-1):
        T+=np.sign(dz)*(abs(dz)==i)*t[i,dx,dy]
    face=(layer==0)|(layer==n)
    U=T.copy();U[face,:]=0;U[:,face]=0
    B2=sum((n-i-1)*np.sum(t[i]**2) for i in range(1,n-1))
    C2=np.sum(t**2)
    return T,U,np.sign(n/2-layer),float(B2),float(C2)


def features(q,p,K,U,a,m,eps):
    q3=q**3;F=q@K+eps*q3
    ke=(p*p)@a/2
    # Symmetric splitting of each nearest-neighbour bond.
    adj=np.diag(np.diag(K))-K
    pot=(q*q)@a/2+eps*(q**4)@a/4+((q*q)*adj.sum(axis=1)-2*q*(q@adj)+(q*q)@adj)@a/4
    H=3*eps*np.sum((p@U)*q*q*p,axis=1)/(2*m)
    pos=eps*np.sum((F@U)*q3,axis=1)/(2*m)
    return np.stack([ke+pot,ke,H,pos],axis=1)


def virial(q,p,K,a,m,eps):
    F=q@K+eps*q**3
    v=((F*q**3-3*q*q)@a)/m
    stress=3*((p*p-1)*q*q)@a/m
    return v,stress


def run(n,m,count,seed):
    eps=n**-.5;K=stiffness(n,m);chol=np.linalg.cholesky(np.linalg.inv(K))
    rng=np.random.default_rng(seed)
    T,U,a,B2,C2=matrices(n,m,rng)
    static=4096
    q,p,*_=draw(rng,static,chol,eps)
    q=q[::2];p=p[::2]
    feat=features(q,p,K,U,a,m,eps)
    gram=feat.T@feat/static
    vals,vec=np.linalg.eigh(gram)
    assert min(vals)>0
    white=(vec/np.sqrt(vals))@vec.T
    # Directional complex-step derivative on a dense kernel distinct from old single-distance checks.
    v0,s0=virial(q,p,K,a,m,eps)
    virial_scale=float(np.sqrt(np.mean((v0-s0)**2)))
    q,p=q[:32],p[:32];dq=p;dp=-q@K-eps*q**3
    z=1e-24j
    diff=eps*np.sum(((p+z*dp)@U)*(q+z*dq)**3,axis=1).imag/(2*m*z.imag)
    exact=feat[:32,2]-feat[:32,3]
    interior=np.ones(len(a),dtype=bool);interior[:m*m]=False;interior[-m*m:]=False
    errs=[float(abs(np.sum(U*U)/(2*m*m)-B2)),
          float(abs((T@K-K@T)[np.ix_(interior,interior)]).max()),float(abs(diff-exact).max())]
    face=np.zeros(len(K));face[:m*m]=1;face[-m*m:]=1
    dzdt=(((p+z*(dp-face*p))*(q+z*dq)**3)@a).imag/(m*z.imag)
    errs.append(float(abs(dzdt-(s0[:32]-v0[:32]-(p*face*q**3)@a/m)).max()))
    assert max(errs)<1e-9
    fine=n/64;coarse=2*fine
    kernels=[nonlinear_stream(n,m,eps,h) for h in (fine,coarse)]
    data=[];Z=[];V=[];ledger=0.
    for i in range(0,count,8):
        b=min(8,count-i)
        q,p,*_=draw(rng,b,chol,eps)
        q=q[::2];p=p[::2]
        Z.append(features(q,p,K,U,a,m,eps)@white)
        v,st=virial(q,p,K,a,m,eps)
        V.append((v-st)/virial_scale)
        qq=np.tile(q,(4,1));pp=np.concatenate((p,p,-p,-p))
        out=[]
        noise=rng.normal(size=(128,2,4*b,2*m*m))
        for mul,(K2,ix,step,energy) in enumerate(kernels):
            factor=mul+1;h=fine*factor
            q1,p1=qq.copy(),pp.copy()
            e0=energy(q1,p1);bath=np.zeros((4*b,2));Y=[]
            for j in range(256//factor):
                xi=(noise[j//2,j%2] if mul==0 else noise[j].sum(axis=0)/np.sqrt(2))
                q1,p1,_,w=step(q1,p1,xi)
                bath+=((xi**2-w**2)/2).reshape(4*b,2,m*m).sum(axis=2)
                if (j+1)*factor in (64,128,256):
                    ledger=max(ledger,float(abs(energy(q1,p1)-e0-bath.sum(axis=1)).max()))
                    Y.append(((bath[:,0]-bath[:,1])/(2*m*np.sqrt((j+1)*h))).reshape(4,b).T)
            out.append(np.stack(Y,axis=1))
        data.append(np.stack(out,axis=1))
    Y=np.concatenate(data,axis=0);Z=np.concatenate(Z);V=np.concatenate(V)
    records=[]
    for j in range(3):
        A=Y[:,0,j,:];C=Y[:,1,j,:]
        signed=lambda v: -v[:,:2].mean(axis=1)*v[:,2:].mean(axis=1)/2
        norm=lambda v: (v[:,0]*v[:,1]+v[:,2]*v[:,3])/2
        v=Z*A.mean(axis=1)[:,None]
        # Distinct independent midpoint pairs for the squared feature projection.
        sv=v.sum(axis=0);ss=(v*v).sum()
        total=sv@sv-ss;u=total/(count*(count-1))
        omit=(total-2*np.sum(v*(sv-v),axis=1))/((count-1)*(count-2))
        se=float(np.sqrt((count-1)*np.mean((omit-omit.mean())**2)))
        records.append(dict(time=n*2**j,midpoint_signed_half=stats(signed(A)),
                         midpoint_norm_square=stats(norm(A)),normalized_virial_heat=stats(V*A.mean(axis=1)),feature_projection_square=[float(u),se],
                         signed_fine_minus_coarse=stats(signed(A)-signed(C))))
    assert ledger<1e-8
    return dict(n=n,M=m,epsilon=eps,seed=seed,independent_midpoints=count,independent_static_gram=static,
                fine_step=fine,coarse_step=coarse,features=['half_slab_energy','half_kinetic','angular_dense','position_dense'],
                gram_eigenvalues=vals.tolist(),kernel_B2=B2,kernel_C2=C2,
                matrix_and_generator_errors=errs,maximum_first_law_error=ledger,results=records)


if __name__=='__main__':
    print(json.dumps(dict(description='Finite original-slab diagnostic. Independent midpoint records, shared noise only across step sizes. Standard errors are across midpoint states, conditional on the independent static Gram estimate.',
                          slabs=[run(3,3,192,10403),run(5,4,192,10405)]),indent=2))
