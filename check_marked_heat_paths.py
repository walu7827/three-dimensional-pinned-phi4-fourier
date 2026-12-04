"""Independent Gibbs training and held-out nonlinear slab paths. Measure the
effect on the R137 square of deleting repeated transverse labels. Fits use
all translation and inversion invariant, axially odd q-quadratics. This is
a finite-window experiment, without a DC or large-slab extrapolation."""
import itertools,json
import numpy as np
from check_reverse import stiffness,draw

def run(n,M,seed,S=384,train=4096,*,by_mass=False):
    D=M*M;N=n+1;e=n**-.5;K=stiffness(n,M);ch=np.linalg.cholesky(np.linalg.inv(K))
    rng=np.random.default_rng(seed)
    sg=np.zeros(N);sg[0]=1.;sg[-1]=-1.;P=np.diag(abs(sg));I=np.eye(N);Z=I*0
    ff=np.r_[np.arange(D),np.arange(D*n,D*N)]
    code=lambda x,y:(x%M)*M+y%M
    neg=np.array([code(-x,-y) for x,y in itertools.product(range(M),repeat=2)])
    reps=np.flatnonzero(np.arange(D)<=neg)
    def four(q):
        return np.fft.fft2(q.reshape(-1,N,M,M),axes=(-2,-1),norm='ortho').reshape(-1,N,D)
    def qs(s):return np.concatenate([draw(rng,128,ch,e)[0][::2] for _ in range(s//128)])
    if by_mass:
        from check_face_band_edges import mass_groups
        labels_by_mass=mass_groups(M)
        unique=list(dict.fromkeys(labels_by_mass))
        masks=np.array([[v==w for v in labels_by_mass] for w in unique])
    triples=[]; tot=0
    for i,j,k in itertools.combinations_with_replacement(range(D),3):
        l=code(-(i//M+j//M+k//M),-(i%M+j%M+k%M))
        labels=[min(v,neg[v]) for v in [i,j,k,l]]
        if by_mass:labels=[labels_by_mass[z] for z in [i,j,k,l]]
        mult=len(set(itertools.permutations([i,j,k])));tot+=mult
        if len(set(labels))<4:triples.append((i,j,k,l,mult))
    assert tot==D**3
    i,j,k,l,wt=np.array(triples).T
    qi,qj=np.triu_indices(N)
    def feat(Q):
        a=(Q[:,qi,:][:,:,reps]*Q[:,qj,:][:,:,reps].conj()).real
        b=(Q[:,n-qi,:][:,:,reps]*Q[:,n-qj,:][:,:,reps].conj()).real
        return (a-b).reshape(len(Q),-1)
    def cubic(q,Q,L):
        Y=np.einsum('xyk,syk->sxk',L,Q,optimize=True)
        yr=np.fft.ifft2(Y.reshape(-1,N,M,M),axes=(-2,-1),norm='ortho').real.reshape(q.shape)
        full=e*np.sum(q**3*yr,axis=1)
        if by_mass:
            def filtered(X):
                return np.fft.ifft2((X[None,:,:,:]*masks[:,None,None,:]).reshape(len(masks),-1,N,M,M),
                                    axes=(-2,-1),norm='ortho').real.reshape(len(masks),len(q),-1)
            qr,ys=filtered(Q),filtered(Y)
            distinct=np.zeros(len(q))
            for a in range(len(qr)):
                for b,c,d in itertools.combinations([u for u in range(len(qr)) if u!=a],3):
                    distinct+=np.einsum('ij,ij,ij,ij->i',ys[a],qr[b],qr[c],qr[d])
            raw_mark=full-6*e*distinct
        else:
            mark=(Q[:,:,i]*Q[:,:,j]*Q[:,:,k]*Y[:,:,l]).real
            raw_mark=e*np.einsum('sxt,t->s',mark,wt)/D
        return np.column_stack((full,raw_mark)),Y
    def fit():
        Q=four(qs(train)); Ls=[]
        for k0 in range(D):
            A0=Q[:,:,k0];cv=(A0.conj().T@A0).real/train;cv=(cv+cv[::-1,::-1])/2
            A=np.block([[Z,I],[-np.linalg.inv(cv),-P]])
            B=np.block([[Z,Z],[Z,np.diag(sg)/M]])
            lam,U=np.linalg.eig(A);V=np.linalg.inv(U);X=(V.T@(-(U.T@B@U)/(lam[:,None]+lam))@V).real
            assert np.max(abs(A.T@X+X@A+B))<1e-9
            Ls.append(X[N:,:N])
        L=np.stack(Ls,axis=2);q=qs(train);Q=four(q)
        raw=np.concatenate([cubic(qq,four(qq),L)[0] for qq in np.array_split(q,32)])
        beta=np.linalg.lstsq(feat(Q),raw,rcond=1e-10)[0]
        return L,beta
    fits=[fit(),fit()]
    def reading(q,p,fit):
        Q=four(q);raw,Y=cubic(q,Q,fit[0]);v=raw-feat(Q)@fit[1]
        ep=np.einsum('sxk,sxk->s',four(p).conj(),Y).real
        return v,ep
    out=[];h=1/24
    for _ in range(S//32):
        q,p=draw(rng,32,ch,e)[:2];q=q[::2];p=p[::2]
        xx=[(q.copy(),p.copy()),(q.copy(),p.copy())]
        A=np.zeros((2,2,32,2));samples=np.zeros((2,2,2,32,3))
        r0=[reading(q,p,fit) for fit in fits];last=[[o[0] for o in r0] for _ in xx]
        for s in range(24*n):
            z1,z2=rng.standard_normal((2,32,2*D))
            zz=(np.exp(-h)*z1+z2)/np.sqrt(1+np.exp(-2*h))
            for b,ns in enumerate(((z1,z2),(zz,))):
                q,p=xx[b];dt=h*(1+b)
                for noise in ns:
                    p-=dt/2*(q@K+e*q**3);q+=dt/2*p
                    p[:,ff]=np.exp(-dt)*p[:,ff]+np.sqrt(-np.expm1(-2*dt))*noise
                    q+=dt/2*p;p-=dt/2*(q@K+e*q**3)
                    for f,fit0 in enumerate(fits):
                        vv,end=reading(q,p,fit0);A[b,f]+=dt/2*(vv+last[b][f]);last[b][f]=vv
                        if s+1 in (12*n,24*n) and noise is ns[-1]:
                            t=(s+1)/12;z=A[b,f,:,0]+end-r0[f][1];v=A[b,f,:,1]
                            samples[b,f,int(s+1==24*n)]=np.array([z*z,v*v,2*z*v-v*v]).T/(2*t)
        out.append(samples)
    V=np.concatenate(out,axis=3)
    def stats(x):return dict(mean=x.mean(axis=1).tolist(),se=(x.std(axis=1,ddof=1)/np.sqrt(S)).tolist())
    return dict(n=n,M=M,seed=seed,paths=S,covariance_draws_per_fit=train,projection_draws_per_fit=train,
        marked_fraction=float(wt.sum()/tot),times=[n,2*n],steps=[h,2*h],columns=['full_square','marked_self','full_minus_deleted'],
        fine=stats(V[0,0]),paired_step_change=stats(V[1,0]-V[0,0]),paired_fit_change=stats(V[0,1]-V[0,0]))
if __name__=='__main__': print(json.dumps([run(3,2,138032),run(3,3,138033)],indent=2))
