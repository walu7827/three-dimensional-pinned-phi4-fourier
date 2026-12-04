"""R149: anti-diagonal inverse, true finite-time trajectories and independent
face readings. No steady fit. All Gibbs covariance training precedes holdout."""
import json
import numpy as np
from check_reverse import stiffness,draw

def sym(M):return (M+M.T)/2

def columns(E,K,inv,n,D):
    """Left construction. Interior is skew; use only face columns to repair it."""
    N=n+1;view=lambda q:q.reshape(N,D,N,D).transpose(0,2,1,3)
    t=view(2*E).copy();t[0]=0;t[n]=0;t[:,0]=0;t[:,n]=0
    for j in range(n-1,0,-1):t[j,1:n]+=t[j+1,2:N]
    J=0*K;b=view(J)
    for r in range(1,N):
        for i in range(N-r):
            j=i+r
            b[i,j]=-t[j,j]/2 if r==1 else b[i+1,j-1]-t[i+1,j]
            b[j,i]=-b[i,j].T
    d=E-sym(K@J);F=np.r_[0:D,n*D:N*D]
    B=0*K;B[:,F]=2*d[:,F];B[np.ix_(F,F)]/=2
    return J+inv@B

def solve(n,m,K,e,S,A):
    D=m*m;N=n+1;ii=np.arange(len(K))//D
    mirror=np.arange(len(K)).reshape(N,D)[::-1].ravel()
    flip=lambda a:a[np.ix_(mirror,mirror)]
    c=S.diagonal();cb=c[(n//2)*D];H=K+3*e*cb*np.eye(len(K));inv=np.linalg.inv(H)
    P=(ii[:,None]+ii<n)+.5*(ii[:,None]+ii==n)
    def right(E):
        J=columns(P*E,H,inv,n,D)
        return J-flip(J)
    def g(R,u):
        return 3*e*(sym(u[:,None]*R)+np.diag((S*R).sum(1)))
    B=A@K/(2*m);L=0*B
    for j in range(120):
        T=right(-g(B,c)-g(L,c-cb))
        if np.max(abs(T-L))<3.e-16:break
        L=T
    R=B+T;core=slice(D,n*D)
    err=max(np.max(abs(sym(K@R)+g(R,c))),np.max(abs(sym(R)[core,core])))
    assert err<2.e-11,err
    return R,dict(iterations=j+1,residual=float(err),correction_hs=float(np.linalg.norm(T)))

def train(n,m,K,e,chol,rng,count):
    D=m*m;N=n+1;idx=np.arange(len(K)).reshape(N,m,m)
    q=draw(rng,count,chol,e)[0][::2];S=q.T@q/len(q)
    for ax in range(3):
        p=np.flip(idx,ax).ravel();S=(S+S[np.ix_(p,p)])/2
    return sum(S[np.ix_(p,p)] for p in [np.roll(idx,(a,b),(1,2)).ravel() for a in range(m) for b in range(m)])/D

def kernels(n,m):
    # All use the full transverse resolvent weights. Second test takes just the first sine mode.
    D=m*m;u=np.arange(1,n-1);t=np.pi*u/(n-1)
    L=stiffness(1,m)[:D,:D]-np.eye(D)
    # Left diagonal in a one-bond free chain is a-1. L is a-2.
    V=np.sqrt(2/(n-1))*np.sin(t[:,None]*u)
    x=np.array([np.linalg.inv(L+(4-4*np.cos(z))*np.eye(D)) for z in t])
    ans=[]
    for mask in [np.ones(len(t)),u==1]:
        b=np.einsum('jm,j,j,jab->mab',V,V[:,0],mask,x)
        A=np.zeros(((n+1)*D,)*2)
        for j,w in enumerate(b,1):A+=np.kron(np.eye(n+1,k=-j),w)
        ans.append(A-A.T)
    return ans

def run(n,m,seed,paths=768):
    D=m*m;K=stiffness(n,m);e=n**-.5;chol=np.linalg.cholesky(np.linalg.inv(K))
    tr,te=map(np.random.default_rng,np.random.SeedSequence(seed).spawn(2))
    S=train(n,m,K,e,chol,tr,8192);fits=[solve(n,m,K,e,S,A) for A in kernels(n,m)]
    F=np.r_[0:D,n*D:(n+1)*D];sg=np.repeat([1.,-1.],D);c=S.diagonal()
    def read(q,p,d,v):
        out=[-(p[:,F]*v[:,F]*sg).sum(1)/D]
        for R,_ in fits:
            w=q@R.T;y=d@R.T
            u=-e*((3*(q*q-c)*d*w+(q**3-3*c*q)*y-6*q*d*(R*S).sum(1)).sum(1))/m
            g=(v*w+p*y).sum(1)/m
            div=((v*(p@R.T)+p*(v@R.T)).sum(1)-(v[:,F]*w[:,F]+p[:,F]*y[:,F]).sum(1))/m
            out.extend([u,g,div])
        return np.stack(out,1)
    def step(q,p,d,v,dt,xi):
        def kick(q,p,d,v):return p-dt/2*(q@K+e*q**3),v-dt/2*(d@K+3*e*q*q*d)
        p,v=kick(q,p,d,v);q=q+dt/2*p;d=d+dt/2*v
        r=np.exp(-dt);amp=np.sqrt(-np.expm1(-2*dt))
        p[:,F]=r*p[:,F]+amp*xi;v[:,F]=r*v[:,F]+amp*sg*xi/4
        q=q+dt/2*p;d=d+dt/2*v;p,v=kick(q,p,d,v)
        return q,p,d,v
    rows=[]
    for j in range(paths//32):
        q,p=draw(te,32,chol,e)[:2];q=q[::2];p=p[::2];both=[]
        xi=te.normal(size=(8*n*24,len(q),len(F)));r=np.exp(-1/24)
        # Conditional Gaussian bridge preserves the original 1/24 and 1/12 paths.
        aux=np.random.default_rng(np.random.SeedSequence([seed,14948,j])).normal(size=xi.shape)
        t=np.exp(-1/48);fine=np.empty((2*len(xi),len(q),len(F)))
        fine[::2]=(t*xi+aux)/np.sqrt(1+t*t);fine[1::2]=(xi-t*aux)/np.sqrt(1+t*t)
        for dt,z in [(1/12,(r*xi[::2]+xi[1::2])/np.sqrt(1+r*r)),(1/24,xi),(1/48,fine)]:
            state=q,p,0*q,0*p;old=total=np.zeros((len(q),7));times=[]
            for i,u in enumerate(z,1):
                state=step(*state,dt,u);cur=read(*state);total=total+dt/2*(old+cur);old=cur
                if i in [round(a*n/dt) for a in [1,2,4,8]]:
                    val=total/(i*dt);val[:,0]+=.5;val[:,[2,5]]=cur[:,[2,5]]/(i*dt)
                    err=val[:,[1,4]]-val[:,[2,5]]+val[:,[3,6]]
                    times.append(np.concatenate([val,err],1))
            both.append(np.stack(times,1))
        rows.append(np.stack(both,1))
    a=np.concatenate(rows)
    def ms(x):return dict(mean=x.mean(0).tolist(),se=(x.std(0,ddof=1)/np.sqrt(len(x))).tolist())
    return dict(n=n,M=m,seed=seed,paths=paths,training=8192,fit=[r for _,r in fits],steps=[1/12,1/24,1/48],
       time_over_n=[1,2,4,8],columns=['net','all','end_all','face_all','first_sine','end_first','face_first','error_all','error_first'],
       fine=ms(a[:,2]),middle=ms(a[:,1]),coarse_minus_middle=ms(a[:,0]-a[:,1]),middle_minus_fine=ms(a[:,1]-a[:,2]),paired_last_minus_second=ms(a[:,2,-1]-a[:,2,1]))
if __name__=='__main__':print(json.dumps([run(5,2,149502),run(7,3,149703)],indent=2))
