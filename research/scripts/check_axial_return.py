"""R108. Positive-width quadratic elimination, and spectra in the original three-dimensional slab."""
import json
import numpy as np
from check_interior_heat import reference
from check_reverse import draw
from check_last_force import nonlinear_stream,stats


def algebra(n,m):
    eps=n**-.5;K,Kh,c,A,C,err=reference(n,m,eps)
    V=len(K);D=m*m;N=n+1;r=N//2;I=np.eye(2*V);B=np.vstack((np.linalg.inv(Kh),np.zeros_like(Kh)))
    rate=lambda H:A.T@H+H@A
    def T(H):return (3*eps*(B*(H@B)).sum(axis=0)).reshape(N,D).mean(axis=1)[:r]
    def F(x):
        a=np.zeros(N);a[:r]=x;a[-r:]=-x[::-1]
        return np.diag(np.r_[np.repeat(a,D),np.zeros(V)])
    feeds=[F(v) for v in np.eye(r)]
    T0=np.stack([T(f) for f in feeds],axis=1)
    sign=np.zeros(V);sign[:D]=.5;sign[-D:]=-.5;sig=np.diag(np.r_[np.zeros(V),sign])
    def fro(H):return np.linalg.norm(H)
    rows=[]
    for z in (0.,1/n**3,1/n,1.):
        Az=A-z*I/2;U=np.linalg.inv(I-Az/8);R=2*U-I
        powers=[R]
        while np.linalg.norm(powers[-1],ord=np.inf)>1e-14:powers.append(powers[-1]@powers[-1])
        def solve(H):
            C=U.T@H@U/4
            for R in powers:C=C+R.T@C@R
            return (C+C.T)/2
        Q=[solve(f) for f in feeds]
        J=np.eye(r)+T0-z*np.stack([T(q) for q in Q],axis=1)
        residual=[];rat=[]
        for H in (sig,feeds[0]):
            base=solve(H)
            x=np.linalg.solve(J,T(z*base-H));out=base+sum(a*q for a,q in zip(x,Q))
            residual.append(float(fro(z*out-rate(out)-F(T(rate(out)))-H)/fro(H)))
            rat.append(float(fro(out-base)/fro(base)))
        rows.append(dict(width=z,layer_matrix_size=r,condition=float(np.linalg.cond(J)),
                         relative_residual=residual,relative_change_from_free=rat))
    coeff=B.T@C[:,V:]
    assert max(max(v['relative_residual']) for v in rows)<1e-9
    assert max(abs(coeff.diagonal()))<1e-12 and rows[0]['relative_change_from_free'][0]<1e-12
    return dict(n=n,M=m,free_heat_lyapunov_residual=err,full_antisymmetry_defect=float(np.max(abs(coeff+coeff.T))),
                site_quadratic_contraction=float(max(abs(coeff.diagonal()))),rows=rows)


def experiment(n,m,count,seed):
    rng=np.random.default_rng(seed);eps=n**-.5
    K,Kh,c,A,C,err=reference(n,m,eps);V=len(K);D=m*m;N=n+1
    chol=np.linalg.cholesky(np.linalg.inv(K));I=np.eye(2*V);T=16*n;step0=n/96;outs=[]
    ks=[(0,0),(1,0)];js=[0,N//2];damp=np.r_[0:D,n*D:V]
    # Track the same edge centres in the model and Hartree comparison (periodic axial fixed point).
    dxy=4*(np.sin(np.pi*np.arange(m)/m)**2)
    disp=1+dxy[:,None,None]+dxy[None,:,None]+4*np.sin(np.pi*np.arange(N)/N)**2
    cm=.2
    for it in range(150):cm=(cm+(1/(disp+3*eps*cm)).mean())/2
    centres=np.array([[np.sqrt(1+3*eps*cm+dxy[a]+dxy[b]+4*e) for e in (0,1)] for a,b in ks])
    widths=(.14,.30);models=[]
    for h in (step0,2*step0):
        _,_,step,E=nonlinear_stream(n,m,eps,h);U=np.linalg.inv(I-h*A/2);R=2*U-I
        models.append((h,step,E,U,R))
    ledger=0.
    for i in range(0,count,12):
        b=min(count-i,12);q,p,*_=draw(rng,b,chol,eps);q=q[::2];p=p[::2]
        raw=rng.normal(size=(round(T/(2*step0)),2,b,2*D));levels=[]
        for l,(h,step,E,U,R) in enumerate(models):
            x=np.c_[q,p];xh=x.copy();tmax=round(T/h);bath=np.zeros(b);signals=[]
            for j in range(tmax):
                xi=raw[j//2,j%2] if l==0 else raw[j].sum(axis=0)/np.sqrt(2)
                q1,p1,_,out=step(x[:,:V],x[:,V:],xi);xn=np.c_[q1,p1]
                hn=xh@R.T+np.sqrt(2*h)*xi@U[:,V+damp].T
                bath+=((xi*xi-out*out)/2).sum(axis=1)
                v=np.stack(((xn+x)[:,:V]/2,(hn+xh)[:,:V]/2)).reshape(2,b,N,m,m)
                v=np.fft.fft2(v[:,:,js],axes=(-1,-2),norm='ortho')
                signals.append(np.stack([v[:,:,:,a,bb] for a,bb in ks],axis=-1))
                x,xh=xn,hn
            ledger=max(ledger,float(max(abs(E(x[:,:V],x[:,V:])-E(q,p)-bath))))
            s=np.array(signals);win=np.sin(np.pi*(np.arange(tmax)+.5)/tmax)**2
            power=abs(np.fft.fft(s*win[:,None,None,None,None],axis=0))**2/(tmax*(win@win))
            om=abs(2*np.pi*np.fft.fftfreq(tmax,h))
            tests=[]
            for g in widths:
                mask=np.min(abs(om[:,None,None]-centres[None,:,:]),axis=-1)<=g
                tests.append((power*mask[:,None,None,None,:]).sum(axis=0))
            levels.append(np.stack(tests,axis=-1).transpose(1,0,2,3,4))
        outs.append(np.stack(levels,axis=1))
    data=np.concatenate(outs);rows=[]
    for j,layer in enumerate(js):
        for ki,k in enumerate(ks):
            for e,g in enumerate(widths):
                a=data[:,0,:,j,ki,e];b=data[:,1,:,j,ki,e]
                rows.append(dict(layer=layer,k=k,width=g,original=stats(a[:,0]),companion=stats(a[:,1]),
                                 original_minus_companion=stats(a[:,0]-a[:,1]),fine_minus_coarse=stats(a[:,0]-b[:,0])))
    assert ledger<1e-8
    return dict(n=n,M=m,states=count,seed=seed,record_duration=T,frequency_grid=2*np.pi/T,
                fine_step=step0,coarse_step=2*step0,widths=widths,bulk_variance=cm,energy_ledger=ledger,rows=rows)


if __name__=='__main__':
    print(json.dumps(dict(quadratic=[algebra(n,m) for n,m in [(3,3),(5,3),(8,3)]],
        original=[experiment(3,3,96,10803),experiment(5,3,96,10805)],
        scope='finite-duration Hann-tapered edge power; same actual Gibbs start for both paths; one standard error over independent starts and futures'),indent=2))
