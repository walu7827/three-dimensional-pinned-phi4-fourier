"""Original nonlinear finite slabs. Predict the forward heat martingale from
additive endpoint tests, with disjoint training and test paths. The exact OU
transition score integrates out noise inside each splitting step."""
import json
import numpy as np
from check_reverse import draw, stiffness


def run(n,M,seed,total=3072):
    K=stiffness(n,M);D=M*M;N=n+1;e=n**-.5
    chol=np.linalg.cholesky(np.linalg.inv(K));rng=np.random.default_rng(seed)
    face=np.r_[0:D,n*D:N*D];eta=np.repeat([1.,-1.],D)
    levels=(1,4,8);b=(n-1)//2
    def feat(q,p):
        q,p=(z.reshape(-1,N,D) for z in (q,p))
        def diff(a):return (a[:,0]-a[:,-1]).mean(1)
        def pair(a,c,j):return ((a[:,j]*c[:,j+1]).mean(1)-
                                (a[:,n-j]*c[:,n-j-1]).mean(1))
        return np.column_stack([diff(q*q),diff(p*p),diff(q*p),pair(p,q,0),
            pair(q,p,b),diff(p**4-6*p*p+3),diff(q*(p**3-3*p))])
    def energy(q,p):
        q,p=q.reshape(-1,N,M,M),p.reshape(-1,N,M,M)
        E=.5*(q*q+p*p)+e/4*q**4
        for ax in (2,3):E+=.5*(q-np.roll(q,1,ax))**2
        E=E.sum((2,3));bond=.25*np.diff(q,axis=1).__pow__(2).sum((2,3))
        E[:,:-1]+=bond;E[:,1:]+=bond
        return E[:,:b+1].sum(1)-E.sum(1)/2
    def curr(q,p):
        q,p=q.reshape(-1,N,D),p.reshape(-1,N,D)
        return -.5*((p[:,b]+p[:,b+1])*(q[:,b+1]-q[:,b])).sum(1)
    allrows=[];knots=[];clock=np.random.default_rng(seed+143000);h=1/16
    for block in range(total//64):
        s=64;q,p,*_=draw(rng,s,chol,e);q=q[::2];p=p[::2]
        X=feat(q,p);E0=energy(q,p);J0=curr(q,p)
        # Finite, uniform mesh including both endpoints, independent of state.
        fac=rng.integers(8,17,s)
        stops=fac[:,None]*n*np.array(levels)[None,:] # units of 1/8
        ks=np.cumsum(2*n*clock.integers(8,17,(s,4)),axis=1)
        krow=np.zeros((s,5,X.shape[1]));krow[:,0]=X;kread=np.zeros(s)
        out=np.zeros((s,2,3,2*X.shape[1]+3))
        states=[[q.copy(),p.copy(),np.zeros(s),np.zeros(s),np.zeros(s),J0.copy()] for a in range(2)]
        for it in range(1,max(stops.max(),ks.max())+1):
            za,zb=rng.normal(size=(2,s,2*D));zc=(np.exp(-h)*za+zb)/np.sqrt(1+np.exp(-2*h))
            for k,zs in enumerate(((za,zb),(zc,))):
                q,p,score,heat,flux,prev=states[k];dt=h*(k+1)
                a=np.exp(-dt);g=np.sqrt(-np.expm1(-2*dt))
                for z in zs:
                    p-=dt/2*(q@K+e*q**3);q+=dt/2*p;old=p[:,face]
                    score+=(eta*(dt*a*old*z/g+.5*(1-2*dt*a*a/g**2)*(z*z-1))).sum(1)
                    new=a*old+g*z;p[:,face]=new;heat+=((new*new-old*old)*eta).sum(1)/4
                    q+=dt/2*p;p-=dt/2*(q@K+e*q**3)
                    now=curr(q,p);flux+=dt/2*(now+prev);prev[:]=now
                if k==0:
                    for j in range(4):
                        v=ks[:,j]==it
                        if v.any():krow[v,j+1]=feat(q[v],p[v])
                        if j==3:kread[v]=score[v]/(M*np.sqrt(24*n))
                for i,R in enumerate(levels):
                    u=stops[:,i]==it
                    if not u.any():continue
                    scale=M*np.sqrt(3*n*R)
                    out[u,k,i]=np.column_stack([X[u],feat(q[u],p[u]),score[u]/scale,heat[u]/scale,
                          (heat[u]-flux[u]-energy(q[u],p[u])+E0[u])/scale])
        allrows.append(out);knots.append(np.column_stack([krow.reshape(s,-1),kread]))
    data=np.concatenate(allrows);num=total//2;nf=7
    def stats(y):
        return [float(y.mean()),float(y.std(ddof=1)/np.sqrt(len(y)))]
    def fit(x,y):
        cen=x[:num].mean(0);X=x-cen
        a=np.linalg.lstsq(X[:num],y[:num]-y[:num].mean(),rcond=1e-9)[0]
        pred=X[num:]@a
        return stats(2*y[num:]*pred-pred**2)
    rows=[]
    for i,R in enumerate(levels):
        d=data[:,0,i];x=d[:,:2*nf];y,q,res=d[:,-3:].T
        # Independent-fit whitened cross covariance; sampling raises op norm.
        cov=x[:num].T@x[:num]/num
        def invsqrt(c):
            v,U=np.linalg.eigh(c);return (U*v**-.5)@U.T
        sing=np.linalg.svd(invsqrt(cov[:nf,:nf])@cov[:nf,nf:]@invsqrt(cov[nf:,nf:]),compute_uv=False)
        dd=data[:,1,i,-3:]-d[:,-3:]
        rows.append(dict(R=R,max_feature_correlation=float(sing[0]),held_out_risk_gain=fit(x,y),
                         held_out_terminal_only=fit(x[:,nf:],y),score_second_moment=stats(y*y),
                         segment_heat_variance=stats(q*q),coarse_minus_fine_heat_square=stats((q+dd[:,1])**2-q*q),
                         coarse_minus_fine_score_square=stats((y+dd[:,0])**2-y*y),
                         cut_balance_rms=float(np.sqrt(np.mean(res**2))),
                         coarse_cut_balance_rms=float(np.sqrt(np.mean((res+dd[:,2])**2)))))
    ks=np.concatenate(knots);ky=ks[:,-1];kx=ks[:,:-1]
    multi=dict(crossings_per_block=2,independent_blocks=4,knots=5,additive_held_out_gain=fit(kx,ky),
               endpoint_only_held_out_gain=fit(np.column_stack([kx[:,:nf],kx[:,-nf:]]),ky))
    return dict(multi=multi,n=n,M=M,epsilon=e,seed=seed,paths=total,training_paths=num,steps=[h,2*h],cut=b,rows=rows,
                endpoint_features=['mirror differences of q^2','p^2','qp','bond pq','cut qp','p^4-6p^2+3','q(p^3-3p)'],
                time_mesh='t=n R U, U uniformly in {8,...,16}/8',stats='mean and one independent-path standard error')
if __name__=='__main__':
    print(json.dumps([run(3,2,143032),run(5,3,143053)],indent=2))
