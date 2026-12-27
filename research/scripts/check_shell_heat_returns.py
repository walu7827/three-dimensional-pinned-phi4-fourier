"""Open nonlinear slabs. Pair two initial phases on exactly the same two-site
potential shell, using rejection at the curve-time density. Both paths use
identical two-face increments. Only finite-time physical response is sampled."""
import json,numpy as np
from check_section_response import layer
from check_reverse import draw

def run(n,m,seed,count=128):
    D=m*m;N=n+1;K,eps,c,H=layer(n,m);rng=np.random.default_rng(seed)
    G=np.linalg.cholesky(np.linalg.inv(K));I=np.arange(1,n-1);face=np.r_[:D,n*D:N*D]
    L=len(K);fr=np.diag(np.isin(np.arange(L),face).astype(float));A=np.block([[K*0,np.eye(L)],[-H,-fr]])
    eta=np.r_[np.ones(D),-np.ones(D)];S0=np.zeros_like(A);S0[L+face,L+face]=eta
    val,U=np.linalg.eig(A);Ui=np.linalg.inv(U)
    HH=(Ui.T@(-(U.T@S0@U)/(val[:,None]+val[None,:]))@Ui).real;HH=(HH+HH.T)/2
    assert np.linalg.norm(A.T@HH+HH@A+S0)<2e-9
    def quad(q,p):
        X=np.hstack([q,p]);return np.sum((X@HH)*X,axis=1)/(2*m)
    def last(q,p):
        return (eps/m)*np.sum((q**3-3*c*q)*(np.hstack([q,p])@HH[:,L:]),axis=1)
    def pull(B):
        q,p,*_=draw(rng,B,G,eps);return q[::2],p[::2]
    tr=np.concatenate([pull(32)[0] for _ in range(16)]).reshape(-1,N,D)
    grad=(tr[:,I]-tr[:,I+1])/2;M=np.zeros((len(I),len(I)));f3=np.zeros_like(tr)
    f3[:,I]-=tr[:,I+1]**3;f3[:,I+1]+=tr[:,I]**3
    for k,i in enumerate(I):
        v=np.zeros_like(tr);v[:,i]=-tr[:,i+1];v[:,i+1]=tr[:,i]
        M[:,k]=(grad*(v[:,I]+v[:,I+1])).mean((0,2))
    lam=np.linalg.solve(M,(grad*(f3[:,I]+f3[:,I+1])).mean((0,2)))
    def step(q,p,z,h,par,v=None,w=None,paired=False):
        mart=0.
        for turn in (0,1):
            chi=eps*(q**3-3*c*q)
            if v is not None:w-=h/2*(v@H+chi)
            p-=h/2*(q@H+par*chi)
            if turn==0:
                q+=h*p/2
                if v is not None:v+=h*w/2;w[:,face]*=np.exp(-h);v+=h*w/2
                if paired:
                    size=len(q)//2;dx=np.hstack([q[:size]-q[size:],p[:size]-p[size:]]);dx[:,L+face]*=np.exp(-h)
                    mart=np.sqrt(-np.expm1(-2*h))/m*((dx@HH[:,L+face])*z[:size]).sum(1)
                p[:,face]=np.exp(-h)*p[:,face]+np.sqrt(-np.expm1(-2*h))*z
                q+=h*p/2
        return mart
    def bath(p):return ((p[:,:D]**2).sum(1)-(p[:,-D:]**2).sum(1))/(2*m)
    def bd(p,w):return ((p[:,:D]*w[:,:D]).sum(1)-(p[:,-D:]*w[:,-D:]).sum(1))/m
    err=0;vals=[];tries=0;paired_rows=[]
    for _ in range(count//16):
        q,p=pull(16);q2=q.copy();Z=[];W=[]
        for j,x in enumerate(q):
            i=rng.choice(I);y=rng.integers(D);ix=np.array([(i+1)*D+y,i*D+y]);s=x[ix].copy()
            B=K[np.ix_(ix,ix)];a=(x@K)[ix]-s@B
            U=lambda s:.5*s@B@s+a@s+eps*(s**4).sum()/4
            F=lambda s:s@B+a+eps*s**3
            def source(s):
                f=s**3-lam[i-1]*s
                return F(s)[0]*f[1]-F(s)[1]*f[0]
            center=s.copy()
            for k in range(10):center-=np.linalg.solve(B+np.diag(3*eps*center**2),F(center))
            e=U(s);top=np.sqrt(max(e-U(center),0)/3)+1e-7
            while True:
                tries+=1;th=rng.uniform(0,2*np.pi);d=np.array([np.cos(th),np.sin(th)])
                lo=0.;hi=top
                for k in range(49):
                    r=(lo+hi)/2
                    if U(center+r*d)<e:lo=r
                    else:hi=r
                t=center+(lo+hi)/2*d;speed=F(t)@d/((lo+hi)/2)
                assert speed>6-1e-8
                if rng.random()*speed<6:break
            q2[j,ix]=t;err=max(err,abs(U(t)-e));Z.append(source(s));W.append(source(t))
        size=len(q);q=np.vstack([q,q2]);p=np.vstack([p,p])
        coef=eps/(4*m)*len(I)*D*(np.array(Z)-np.array(W))
        noise=rng.normal(size=(n*32,size,len(face)));obs=[];diagn=[]
        for level,h in enumerate([1/16,1/32]):
            dec=np.exp(-1/32);zs=(dec*noise[::2]+noise[1::2])/np.sqrt(1+dec**2) if not level else noise
            states=[(q.copy(),p.copy()) for _ in range(4)]
            v=np.zeros_like(q);w=np.zeros_like(q);out=np.zeros((5,2*size))
            delta=lambda x:x[:size]-x[size:]
            qstart=delta(quad(q,p));old=delta(bath(p)+last(q,p));ds=0.;ms=0.;zw=0.
            for k,z in enumerate(zs):
                z=np.tile(z,(2,1))
                for idx,((x,y),par) in enumerate(zip(states,[1.,0.,.1,.05])):
                    mm=step(x,y,z,h,par,v if idx==1 else None,w if idx==1 else None,paired=idx==0)
                    if idx==0:ms+=mm
                t=(k+1)*h/n
                xx,pp=states[0];zz=last(xx,pp);new=delta(bath(pp)+zz);ds+=h*(new+old)/2;old=new
                if t>=.5:
                    zw+=h*np.sin(2*np.pi*(t-.5))**2*delta(zz)
                    tab=[bath(yy) for xx,yy in states];jet=bd(states[1][1],w)
                    out+=h*np.sin(2*np.pi*(t-.5))**2*np.stack([tab[1],tab[0]-tab[1],jet,(tab[2]-tab[1])/.1-jet,(tab[3]-tab[1])/.05-jet])
            obs.append(((out[:,:size]-out[:,size:])*coef).T)
            diagn.append(np.stack([delta(quad(*states[0]))-qstart+ds-ms,coef*zw],axis=1))
        vals.append(np.asarray(obs).transpose(1,0,2));paired_rows.append(np.asarray(diagn).transpose(1,0,2))
    a=np.concatenate(vals);rms=np.sqrt((a**2).mean(0))
    pr=np.concatenate(paired_rows);rr=np.sqrt((pr[:,:,0]**2).mean(0));assert rr[1]<.65*rr[0]
    assert err<1e-10 and rms[1,4]<.75*rms[1,3]
    return dict(n=n,M=m,eps=eps,seed=seed,training=512,shell_pairs=count,angle_draws=tries,shell_energy_error=err,
        paired_quadratic_ito_path_rms=rr.tolist(),quartic_end_midwindow=float(pr[:,1,1].mean()),quartic_end_se=float(pr[:,1,1].std(ddof=1)/np.sqrt(count)),
        columns=['harmonic','true_minus_H','first_variation'],mean=a[:,:,:3].mean(0).tolist(),
        fine_se=(a[:,1,:3].std(0,ddof=1)/np.sqrt(count)).tolist(),
        first_variation_difference_quotient_rms=rms[:,3:5].tolist())
if __name__=='__main__':print(json.dumps([run(n,m,125000+10*n+m) for n,m in [(6,3),(8,3),(8,4)]],indent=2))
