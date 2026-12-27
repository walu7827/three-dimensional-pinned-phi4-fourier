"""R148. Actual two-face trajectories and the connected position readout.
The static covariance is estimated on disjoint Gibbs samples. Solve only
the specified harmonic matrix and its diagonal feedback. Never fit DC."""
import json
import numpy as np
from check_reverse import draw,stiffness
from check_angular_return import edges

def fit(n,m,K,e,chol,rng,h):
    D=m*m;N=n+1;v=len(K);I=np.eye(v);idx=np.arange(v).reshape(N,m,m)
    q=draw(rng,8192,chol,e)[0][::2];S=q.T@q/len(q)
    for ax in range(3):
        jj=np.flip(idx,ax).ravel();S=(S+S[np.ix_(jj,jj)])/2
    S=sum(S[np.ix_(j,j)] for j in [np.roll(idx,(a,b),(1,2)).ravel() for a in range(m) for b in range(m)])/D
    c=S.diagonal();C=K+np.diag(3*e*c);z=0*K
    F=np.diag(np.repeat([1]+[0]*(n-1)+[1],D))
    V=edges(n,m,8,False)[-1];A=e/(2*m)*(K@V).T
    sym=lambda X:(X+X.T)/2
    diag=lambda X:np.diag((S*X).sum(1))
    E=sym(3*c[:,None]*A)+3*diag(A)
    # Invert K L + 3 eps diag(diag(L Sigma)) = E.
    inv=np.linalg.inv(C);B=inv@E
    d=np.linalg.solve(I+3*e*(S*inv),(B*S).sum(1))
    L=B-3*e*inv*d
    mask=np.minimum(idx//D,n-idx//D).ravel()>h
    far=sym(L)*mask[:,None]*mask;near=sym(L)-far
    drift=np.block([[z,I],[-C,-F]])
    a,U=np.linalg.eig(drift);Ui=np.linalg.inv(U)
    def obs(B):
        return (Ui.T@(-(U.T@B@U)/(a[:,None]+a[None,:]))@Ui).real
    Y=obs(np.block([[z,z],[z,2*far]]))
    def block(M):return np.array([M[j*D,j*D] for j in range(N)])
    Z=[obs(np.block([[-6*e*np.diag(np.repeat(v,D)),z],[z,z]])) for v in np.eye(N)]
    R=np.array([block(diag(t[v:,:v])) for t in Z]).T
    d=np.linalg.solve(np.eye(N)-R,block(diag(Y[v:,:v])))
    Y=sym(Y+np.einsum('i,ijk->jk',d,Z))
    P=Y[v:,v:];G=Y[v:,:v];T=A-e*(L+G);H=L+G
    err=max(np.max(abs(C@L+3*e*diag(L)-E)),np.max(abs(drift.T@Y+Y@drift+np.block([[-6*e*diag(G),z],[z,2*far]]))))
    assert err<1.e-10
    def read(q,p):
        def app(T):
            return ((q**3-3*c*q)*(q@T.T)-3*q*q*(S*T).sum(1)).sum(1)
        f=(q**3*(q@A.T)).sum(1)
        u=app(T);lead=app(A)
        end=((p@H)*q).sum(1)
        face=(p*(p@(F@P).T-q@(F@H).T)).sum(1)
        layer=(p*(p@near)).sum(1)
        return np.stack([f,u,lead,layer,face,end],1)
    def dh(q,p):return ((K@q.T+e*q.T**3).T*(q@H.T)-p*(p@H.T)).sum(1)
    p=rng.normal(size=q[:128].shape);q=q[:128]
    f,u,_,layer,_,_=read(q,p).T
    check=float(np.max(abs(f-u-layer-dh(q,p)-(p*(p@(F@P).T)).sum(1))))
    assert check<1.e-10
    return read,dict(matrix_error=float(err),point_error=check,feedback_inf=float(np.linalg.norm(R,np.inf)),
                     lead_hs=float(np.linalg.norm(A)),correction_hs=float(np.linalg.norm(T-A)))

def run(n,m,h,seed,count=1024):
    K=stiffness(n,m);e=n**-.5;D=m*m;C=np.linalg.cholesky(np.linalg.inv(K))
    rng,train1,train2=map(np.random.default_rng,np.random.SeedSequence(seed).spawn(3))
    fits=[fit(n,m,K,e,C,r,h) for r in (train1,train2)]
    F=np.r_[0:D,n*D:(n+1)*D];sg=np.repeat([1.,-1.],D)
    def read(q,p,d,v):
        return np.stack([f(q+1.e-16j*d,p+1.e-16j*v).imag/(m*1.e-16) for f,_ in fits],axis=1)
    def step(q,p,d,v,dt,xi):
        def kick(q,p,d,v):
            return p-dt/2*(q@K+e*q**3),v-dt/2*(d@K+3*e*q*q*d)
        p,v=kick(q,p,d,v);q=q+dt/2*p;d=d+dt/2*v
        r=np.exp(-dt);amp=np.sqrt(-np.expm1(-2*dt))
        p[:,F]=r*p[:,F]+amp*xi;v[:,F]=r*v[:,F]+amp*sg*xi/4
        q=q+dt/2*p;d=d+dt/2*v;p,v=kick(q,p,d,v)
        return q,p,d,v
    rows=[]
    for j in range(count//32):
        q,p=draw(rng,32,C,e)[:2];q=q[::2];p=p[::2]
        xi=rng.normal(size=(4*n*24,len(q),2*D));r=np.exp(-1/24)
        both=[]
        for dt,noises in [(1/12,(r*xi[::2]+xi[1::2])/np.sqrt(1+r*r)),(1/24,xi)]:
            state=q,p,0*q,0*p;old=total=np.zeros((len(q),2,6));times=[]
            for i,u in enumerate(noises,1):
                state=step(*state,dt,u);cur=read(*state)
                total=total+dt/2*(old+cur);old=cur
                if i in [round(s*n/dt) for s in (1,2,4)]:
                    val=total/(i*dt);val[:,:,5]=-cur[:,:,5]/(i*dt)
                    diff=val[:,:,0]-val[:,:,1]-val[:,:,3:].sum(2)
                    times.append(np.concatenate([val,diff[:,:,None]],2))
            both.append(np.stack(times,1))
        rows.append(np.stack(both,1))
    a=np.concatenate(rows)
    def ms(x):return dict(mean=x.mean(0).tolist(),se=(x.std(0,ddof=1)/np.sqrt(len(x))).tolist())
    return dict(n=n,M=m,depth=h,seed=seed,paths=count,fit_samples_each=8192,neumann_steps=8,fit=[r for _,r in fits],
                steps=[1/12,1/24],axes=['time_over_n=1,2,4','fit=1,2','column'],
                columns=['f','connected','leading_connected','layer','face','negative_endpoint_over_time','balance_error'],
                fine=ms(a[:,1]),coarse_minus_fine=ms(a[:,0]-a[:,1]))
if __name__=='__main__':print(json.dumps([run(3,2,0,148302),run(5,3,1,148503)],indent=2))
