"""First force coefficient divided by epsilon. Independent conserved-ray
quadrature and finite two-face propagation, with and without spectral bins."""
import json
import numpy as np
times=[.375,1.,2.]
def rays(seed,count):
    r=np.random.default_rng(seed);X=r.uniform(size=count)
    def mode():
        k=r.uniform(-np.pi,np.pi,(3,count));w=np.sqrt(1+2*(1-np.cos(k)).sum(0))
        v=np.sin(k[0])/w;u=abs(v);a=4*w*abs(np.sin(k[0]))/((1-np.cos(k[0]))**2+(w+abs(np.sin(k[0])))**2)
        return v,u,a,1/(2*w*w)
    v,u,b,h=mode();V,U,B,H=mode()
    def walls(v,u,b,h,j):
        return (np.where(v>0,1-X,X)+j)/u,(-1)**(j+1)*np.sign(v)*h*b*(1-b)**j
    out=[]
    for t in times:
        net=np.zeros(count);section=np.zeros(count)
        # |v|<=1. Use unfolded cut images, including either direction.
        for j in range(5):
            s,w=walls(v,u,b,h,j)
            for l in range(5):
                q,p=walls(V,U,B,H,l)
                net-=w*p*(s+q<=t)
            for l in range(-5,6):
                q=(l+.5-X)/V
                section+=w*2*H*np.sign(V)*(-1.)**l*(1-B)**abs(l)*((q>=0)&(s+q>=t)&(s+q<=2*t))
        a=1.5/t*np.column_stack([net,section])
        out.append([a.mean(0).tolist(),(a.std(0,ddof=1)/np.sqrt(count)).tolist()])
    plateau=-.75*np.mean(h*H*b*B*u*U/(u+U))
    slope=.5*np.mean(h*b/(u*(2-b)))
    abel=[]
    for z in [1.,.1,.01,.001]:
        def lap(u,b,h):return .5*h*b*(np.exp(-z*X/u)-np.exp(-z*(1-X)/u))/(1+(1-b)*np.exp(-z/u))
        abel.append(float(-1.5*np.mean(lap(u,b,h)*lap(U,B,H))/z**2))
    # Integrate out X and both directions for longer signed triangular records.
    late=[]
    for t in [2.,3.,4.,5.,6.,8.,12.,16.]:
        total=np.zeros(count)
        for j in range(int(t)+1):
            for l in range(int(t)-j+1):
                a=t-j/u-l/U
                same=np.clip(a/(1/u+1/U),0,1)
                # For opposite directions X/u+(1-X)/U runs uniformly between its endpoints.
                opp=np.clip((a-np.minimum(1/u,1/U))/np.maximum(abs(1/u-1/U),1.e-30),0,1)
                total+=(-1.)**(j+l)*(1-b)**j*(1-B)**l*(same-opp)
        val=-.75/t*h*H*b*B*total
        late.append([t,float(val.mean()),float(val.std(ddof=1)/np.sqrt(count))])
    return dict(seed=seed,count=count,means_and_se=out,late_time_mean_se=late,short_plateau=float(plateau),abel_over_cube=abel,
                abel_width=[1.,.1,.01,.001],zero_width_over_cube=float(-slope*slope/2))
def finite(n,M,steps):
    N=n+1;I=np.eye(N);G=np.diag(np.r_[1.,np.zeros(n-1),1.]);e=n**-.5
    axial=np.diff(I,axis=0);K=I+axial.T@axial
    w=2-2*np.cos(np.arange(M)*2*np.pi/M)
    mass,num=np.unique(np.round((w[:,None]+w).ravel(),12),return_counts=True);frac=num/M**2
    def mat(c):return K+3*e*np.diag(c)+mass[:,None,None]*I
    c=np.zeros(N)
    for _ in range(80):
        new=(frac@np.diagonal(np.linalg.inv(mat(c)),axis1=1,axis2=2))
        if np.max(abs(new-c))<1e-14:break
        c=new
    cut=n//2-1;z=0*I;dt=1/steps;grid=np.arange(4*n*steps+1)*dt
    pulses=np.zeros((2,2,len(grid),N))
    for H,f in zip(mat(c),frac):
        a,Q=np.linalg.eigh(H);band=np.floor((np.sqrt(a)+.037)*np.sqrt(n)).astype(int)
        A=np.block([[z,I],[-H,-G]])
        d,U=np.linalg.eig(A);assert d.real.max()<0
        rows=np.array([U[N],U[-1],U[N+cut]+U[N+cut+1],U[cut+1]-U[cut]])
        R=(rows[:,None,:]*np.exp(grid[:,None]*d))@(np.linalg.inv(U)[:,:N]@Q/a)
        assert abs(R.imag).max()<1.e-7
        for i,groups in enumerate([[np.arange(N)],[np.where(band==b)[0] for b in np.unique(band)]]):
            for g in groups:
                l,r,p,q=R.real[:,:,g]@Q[:,g].T
                pulses[i,0]+=f*(l*l-r*r);pulses[i,1]-=f*p*q
    def cum(x):return np.concatenate([0*x[:1],dt*np.cumsum((x[1:]+x[:-1])/2,0)])
    def integral(x):return dt*(x.sum()-(x[0].sum()+x[-1].sum())/2)
    ret=[]
    for a in times:
        t=n*a;k=round(t*steps);ix=np.arange(2*k+1);row=[]
        for X,J in pulses:
            F=cum(J)
            row.append([-1.5/t*integral(X[:k+1]*cum(X)[k::-1]),
                        1.5/t*integral(X[:2*k+1]*(F[2*k-ix]-F[np.maximum(0,k-ix)]))])
        ret.append(row)
    return np.array(ret)
if __name__=='__main__':
    out=[]
    for n in [8,16,24,40]:
        a=finite(n,n,8);b=finite(n,n,16)
        out.append(dict(n=n,M=n,cut=n//2-1,fine=b.tolist(),max_step_difference=float(np.max(abs(a-b)))))
    print(json.dumps(dict(t_over_n=times,columns=['net','internal_half_cut'],finite_order=['full','bin_diagonal'],
                          steps=[1/8,1/16],width='1/sqrt(n)',finite=out,
                          ray=[rays(seed,262144) for seed in (14801,14802)]),indent=2))
