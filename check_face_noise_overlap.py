"""Two real Langevin faces. Short equlibrium samples of oriented block
covariances and of the finite-boundary quadratic identity. No DC fits."""
import json
import numpy as np
from check_reverse import stiffness,draw

def run(n,m,seed,B=192,T=2.):
    rng=np.random.default_rng(seed);d=m*m;N=len(K:=stiffness(n,m))
    eps=1/np.sqrt(n);chol=np.linalg.cholesky(np.linalg.inv(K));I=np.eye(d)
    # beta=e_1/9; c comes from exact free-face recurrence, not the infinite series.
    A=np.array([8/9,1/9]);c=np.array([-1/9,7/9,1/9]);P=np.zeros_like(K);EC=np.zeros_like(K)
    face=np.r_[:d,n*d:N];sign=np.repeat([1.,-1.],d);cw=np.zeros((2*d,N))
    for side in (0,1):
        j=lambda x:n-x if side else x
        sl=lambda x:slice(j(x)*d,(j(x)+1)*d);fsl=slice(side*d,(side+1)*d);sg=1-2*side
        for a,v in enumerate(A):
            for b in range(a+1):P[sl(b),sl(a-b)]+=sg*v*I
        for a,v in enumerate(c):
            EC[sl(0),sl(a)]+=sg*v*I;cw[fsl,sl(a)]+=sg*v*I
    Q=P@K+EC
    assert np.max(abs(Q-Q.T))<1e-14
    def g(q,p):return ((p@P*p+q@Q*q).sum(1))/(4*m)
    def port(q,p):return (p@P[face].T-sign*p[:,face]+q@cw.T)/(2*m)
    def rem(q,p):return eps/(2*m)*((p@P)*q**3).sum(1)
    arr=[]
    for _ in range(B//16):
        q,p,*_=draw(rng,16,chol,eps);q=q[::2];p=p[::2]
        h0=1/32;a0=np.exp(-h0);b0=np.sqrt(-np.expm1(-2*h0));k=round(2*T/h0)
        fine=rng.normal(size=(k,len(q),2*d));cr=(a0*fine[::2]+fine[1::2])/np.sqrt(1+a0*a0)
        levels=[]
        for h,noise in [(2*h0,cr),(h0,fine)]:
            x,y=q.copy(),p.copy();a=np.exp(-h);b=np.sqrt(-np.expm1(-2*h))
            g0=g(x,y);M=np.zeros((len(x),2,5));R=[]
            for j,z in enumerate(noise):
                l=int(j>=len(noise)//2);r0=rem(x,y);y-=h/2*(x@K+eps*x**3);x+=h*y/2
                pre=y[:,face].copy();m0=port(x,y);y[:,face]=a*pre+b*z
                # The exact OU innovation for the reversed momentum path.
                zr=(a*y[:,face]-pre)/b;m1=port(x,-y)
                M[:,l,0]+=(y[:,face]**2-pre**2)@sign/(4*m)
                # Endpoint (left Itô) noise quadrature converges in L2. For
                # the difference of the two sums include the paired same-step
                # quadratic noise correction of Milstein, with zero mean.
                s=np.sqrt(2*h);diag=(np.diag(P)[face]-sign)/(2*m)
                deriv=(P[np.ix_(face,face)]-np.diag(sign))/(2*m)
                def mil(u):return h*((u@deriv*u).sum(1)-sum(diag))
                M[:,l,1]+=s*np.sum(m0*z,axis=1)+mil(z)
                M[:,l,2]+=s*np.sum(m1*zr,axis=1)+mil(zr)
                M[:,l,4]+=h*np.sum(m0**2,axis=1)/T
                x+=h*y/2;y-=h/2*(x@K+eps*x**3)
                M[:,l,3]+=h/2*(r0+rem(x,y))
                if j+1 in (len(noise)//2,len(noise)):
                    g1=g(x,y);R.append(M[:,l,0]-(g1-g0)-(M[:,l,2]-M[:,l,1])/2-M[:,l,3]);g0=g1
            q1,p1,b1=M[:,0,0],M[:,0,1],M[:,0,2];q2,p2,b2=M[:,1,0],M[:,1,1],M[:,1,2]
            levels.append(np.stack([np.mean(np.array(R)**2,axis=0),p1*b2/(2*T),b1*p2/(2*T),p1*p2/(2*T),b1*b2/(2*T),q1*q2/(2*T),M[:,:,4].mean(1)],axis=1))
        arr.append(np.stack(levels,axis=1))
    a=np.concatenate(arr);av=a.mean(0)
    assert av[1,0]<.7*av[0,0]
    return dict(n=n,M=m,seed=seed,eps=eps,samples=B,block=T,steps=[1/16,1/32],beta='one Neumann term; exact residual retained',columns=['ledger_error_squared','early_forward_late_reverse','early_reverse_late_forward','both_forward','both_reverse','net_heat_lag','forward_bracket_over_2t'],mean=av.tolist(),se=(a.std(0,ddof=1)/np.sqrt(B)).tolist())
if __name__=='__main__':print(json.dumps([run(6,3,127603),run(8,3,127803),run(8,4,127804)],indent=2))
