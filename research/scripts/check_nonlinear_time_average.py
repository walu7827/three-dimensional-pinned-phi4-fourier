"""Exact finite-slab Gibbs starts; nonlinear isolated box averages, then
genuine two-face trajectories. W from disjoint training draws. No DC fit."""
import json
import numpy as np
from check_reverse import draw,stiffness

def run(n,m,seed,count=112):
    rng=np.random.default_rng(seed); K=stiffness(n,m);eps=1/np.sqrt(n)
    N=n+1;A=m*m;fs=np.r_[:A,n*A:N*A];chol=np.linalg.cholesky(np.linalg.inv(K))
    def pull(k):
        q,p,*_=draw(rng,k,chol,eps);return q[::2],p[::2]
    V=np.zeros_like(K);I=np.arange(1,n-1)
    for j in range(1,n):
        for x in range(m):
            for y in range(m):
                i=j*A+x*m+y
                for d,dx,dy,v in [(1,0,0,1/9),(2,0,0,2/81),(1,1,0,1/81),(1,-1,0,1/81),(1,0,1,1/81),(1,0,-1,1/81)]:
                    if j-d<1:continue
                    l=(j-d)*A+((x+dx)%m)*m+(y+dy)%m;V[i,l]+=v;V[l,i]-=v
    train=np.concatenate([pull(32)[0] for _ in range(16)])
    # Include axial reflections in training to impose the exact mirror symmetry.
    train=train.reshape(-1,N,A);train=np.concatenate([train,train[:,::-1]]).reshape(-1,N*A)
    h=(train**3@V.T).reshape(-1,N,A);q=train.reshape(-1,N,A)
    z=(q[:,I]-q[:,I+1])/2;G=np.zeros((len(I),len(I)))
    for s,j in enumerate(I):
        e=np.zeros_like(q);e[:,j+1]=q[:,j];e[:,j]=-q[:,j+1]
        G[:,s]=np.mean(z*(e[:,I]+e[:,I+1]),axis=(0,2))
    weights=np.linalg.solve(G,np.mean(z*(h[:,I]+h[:,I+1]),axis=(0,2)))
    W=np.zeros_like(K)
    for j,w in zip(I,weights):
        l=j*A+np.arange(A);W[l+A,l]=w;W[l,l+A]=-w
    def force(q):return q@K+eps*q**3
    def f(q):return eps/(2*m)*np.sum(force(q)*(q**3@V.T-q@W.T),1)
    def step(q,p,dt,xi=None):
        p=p-dt/2*force(q);q=q+dt*p/2
        if xi is not None:
            p[:,fs]=np.exp(-dt)*p[:,fs]+np.sqrt(-np.expm1(-2*dt))*xi
        q=q+dt*p/2
        return q,p-dt/2*force(q)
    def box(q,p,D,dt):
        k=round(D/(2*dt));sg=[];sh=[]
        for sign in (-1,1):
            x,y=q,p;old=f(q);g=np.zeros(len(q));h=np.zeros(len(q))
            for j in range(k):
                x,y=step(x,y,sign*dt);cur=f(x)
                g+=dt*(old+cur)/2
                h+=dt**2*((k-j)*old+(k-j-1)*cur)/2
                old=cur
            sg.append(g);sh.append(h)
        return (sg[0]+sg[1])/D,(sh[1]-sh[0])/D
    rows=[]
    for batch in range(count//16):
        q,p=pull(16);d=np.zeros_like(p);d[:,fs]=rng.choice([-1.,1.],size=(16,len(fs)))
        noise=rng.normal(size=(64,16,len(fs)));coarse=(np.exp(-1/32)*noise[::2]+noise[1::2])/np.sqrt(1+np.exp(-2/32))
        per=[]
        for dt,z in [(1/16,coarse),(1/32,noise)]:
            F,H=box(q,p,1.,dt);Fflip,Hflip=box(q,-p,1.,dt)
            assert np.max(abs(F-Fflip)+abs(H+Hflip))<1e-12
            delta=.0001
            xp,yp=step(q,p,delta);xm,ym=step(q,p,-delta)
            ah=(box(xp,yp,1.,dt)[1]-box(xm,ym,1.,dt)[1])/(2*delta)
            dh=(box(q,p+delta*d,1.,dt)[1]-box(q,p-delta*d,1.,dt)[1])/(2*delta)
            phi=f(q);read=[(F-phi-ah)**2,dh**2,F**2,(phi-F)**2]
            x,y=q,p
            for j,xi in enumerate(z):
                x,y=step(x,y,dt,xi)
                if j+1 in (round(.5/dt),round(1/dt),round(2/dt)):
                    Ft=box(x,y,1.,dt)[0]; read.extend([F*Ft,(phi-F)*(f(x)-Ft)])
            per.append(np.stack(read,axis=1))
        rows.append(np.stack(per,axis=1))
    arr=np.concatenate(rows);avg=arr.mean(0);se=arr.std(0,ddof=1)/np.sqrt(len(arr))
    assert np.sqrt(avg[1,0])<.4*np.sqrt(avg[0,0])
    return dict(n=n,M=m,eps=eps,seed=seed,samples=count,static_training=512,D=1,steps=[1/16,1/32],lags=[.5,1,2],kernel='first two Neumann terms; independent empirical W',columns=['generator_error_squared','face_gradient_squared','F_squared','fast_squared','slow_cov_at_half','fast_cov_at_half','slow_cov_at_one','fast_cov_at_one','slow_cov_at_two','fast_cov_at_two'],mean=avg.tolist(),standard_error=se.tolist())
if __name__=='__main__':
    print(json.dumps([run(6,3,126603),run(8,3,126803),run(8,4,126804)],indent=2))
