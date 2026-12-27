"""Original quartic slab. One group consists of transverse modes with k2=0.
Compare bulk modal exchange with both physical heat baths and end-point storage.
The certificate uses a single noisy face. The independent static experiment
also integrates out the Gaussian momenta in the numerator."""
import json
import numpy as np
from check_reverse import draw, stiffness


def run(n, M, seed, count=768, static_count=8192):
    D, N, eps = M*M, n+1, n**-.5
    K = stiffness(n,M)
    chol = np.linalg.cholesky(np.linalg.inv(K))
    rng = np.random.default_rng(seed)
    # Average along first periodic direction at fixed second coordinate.
    P = np.kron(np.ones((M,M))/M,np.eye(M))
    W = P/M
    off = W - np.diag(W.diagonal())
    faces = np.r_[np.arange(D), np.arange(n*D,N*D)]
    def proj(x):
        return (x.reshape(-1,N,D) @ P).reshape(-1,N*D)
    def energy(q,p):
        return ((p*proj(p)).sum(1)/2 + (proj(q)*(q@K)).sum(1)/2
                + eps*(q**3*proj(q)).sum(1)/4)/M
    def exchange_vector(q):
        return (3*eps/(4*M))*(proj(q**3)-q*q*proj(q))
    def heat(q,p):
        return (exchange_vector(q)*p).sum(1)
    def stats(x):
        return dict(mean=x.mean(0).tolist(),se=(x.std(0,ddof=1)/np.sqrt(len(x))).tolist())
    def contact(q,p):
        qf,pf = q[:,:D],p[:,:D]
        F=(q@K+eps*q**3)[:,:D]
        fp=(p@K+3*eps*q*q*p)[:,:D]
        S=(qf[:,:,None]**2-qf[:,None,:]**2)*off
        S1=2*(qf[:,:,None]*pf[:,:,None]-qf[:,None,:]*pf[:,None,:])*off
        r=np.einsum('bi,bij->bj',F,S)-2*qf@off
        u=-np.einsum('bi,bij->bj',fp,S)-np.einsum('bi,bij->bj',F,S1)+2*pf@off
        num=1.5*eps*(S*S).sum((1,2))
        return np.stack([num,(exchange_vector(q)[:,:D]*r).sum(1),-((pf@W)*u).sum(1),
                         ((r-u)**2).sum(1),(r*r).sum(1)],axis=1)
    static=[]
    for _ in range(static_count//64):
        q,p=draw(rng,64,chol,eps)[:2]
        static.append(contact(q[::2],p[::2]))
    v=np.concatenate(static)
    ss=stats(v)
    ss['paired_numerator_differences']=stats(v[:,1:3]-v[:,:1])
    h=1/24
    times=[n,3*n,6*n]
    evidence=[]
    for _ in range(count//64):
        q,p=draw(rng,64,chol,eps)[:2]
        q=q[::2];p=p[::2]
        start=energy(q,p)
        states=[[q.copy(),p.copy(),np.zeros(64),np.zeros((64,2)),np.zeros((64,2)),heat(q,p)] for i in range(2)]
        rec=np.zeros((64,2,len(times),8))
        for j in range(12*times[-1]):
            z1,z2=rng.standard_normal((2,64,2*D));zc=(np.exp(-h)*z1+z2)/np.sqrt(1+np.exp(-2*h))
            for a,noises in enumerate(((z1,z2),(zc,))):
                dt=h*(1+a);q,p,I,Q,Qall,prior=states[a]
                for z in noises:
                    p-=dt/2*(q@K+eps*q**3);q+=dt*p/2
                    old=p[:,faces].reshape(-1,2,D).copy()
                    p[:,faces]=np.exp(-dt)*p[:,faces]+np.sqrt(-np.expm1(-2*dt))*z
                    new=p[:,faces].reshape(-1,2,D)
                    Q+=((new*(new@P)-old*(old@P)).sum(2))/(2*M)
                    Qall+=((new**2-old**2).sum(2))/(2*M)
                    q+=dt*p/2;p-=dt/2*(q@K+eps*q**3)
                    curr=heat(q,p);I+=dt*(prior+curr)/2;prior=curr
                states[a][-1]=prior
                if (j+1)/12 in times:
                    t=(j+1)/12;de=energy(q,p)-start;U=Q.sum(1);F=Qall-Q
                    cross=-(Q[:,0]*F[:,1]+Q[:,1]*F[:,0])/(4*t)
                    same=-(Q*F).sum(1)/(4*t)
                    rec[:,a,times.index(t)]=np.stack([I**2/(2*t),(U-de)**2/(2*t),
                        (U-de-I)**2/(2*t),U**2/(2*t),cross,same,
                        2*(cross+same)-(U**2-U*Qall.sum(1))/(2*t),
                        (U-de)**2/(2*t)-I**2/(2*t)],axis=1)
        evidence.append(rec)
    vpath=np.concatenate(evidence)
    num,_,_,uu,l2=ss['mean']
    return dict(n=n,M=M,epsilon=eps,seed=seed,paths=count,static_draws=static_count,
                times=times,steps=[h,2*h],fraction=P.trace()/D,
                static_columns=['Hessian_numerator','exchange_times_test','minus_bath_gradient',
                                'test_gradient_cost','test_norm2'],static=ss,
                estimated_lower_bound=[num**2/(uu+2*l2/t) for t in times],
                estimated_dc_lower_bound=num**2/uu,
                path_columns=['bulk_exchange_square','two_face_heat_minus_storage_square','balance_error_square',
                              'two_face_heat_square','opposite_cut','same_face_cut','cut_identity_error','square_difference'],
                fine=stats(vpath[:,0]),coarse_minus_fine=stats(vpath[:,1]-vpath[:,0]))


if __name__=='__main__':
    print(json.dumps([run(3,2,141032),run(4,3,141043)],indent=2))
