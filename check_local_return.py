"""Frozen frequency bands and gluing on small, finite Fourier grids. NumPy only."""
import json
import numpy as np


def col(R, c, amp, nf, mt):
    # Normal and scaled-time carrier in a band of radius const/R.
    # One transverse site samples all transverse momenta with equal weight.
    n = nf*R
    xx = np.arange(n)-(n//2)
    w = np.cos(np.pi*xx/R)**2*(abs(xx)<R/2)
    def mass(carr):
        z = abs(np.fft.fft(w*np.exp(1j*carr*xx)))**2
        return z/z.sum()
    p,beta = .10,1.2
    v0 = np.sqrt(beta-p*p)
    u0 = np.angle((p+1j*v0)**2)
    xi,theta = [2*np.pi*np.fft.fftfreq(n)]*2
    ps,pt = mass(v0+c/R),mass(u0)
    dtheta = 4*np.sin(np.pi*np.arange(mt)/mt)**2
    energy = np.unique((3+dtheta[:,None]+dtheta[None,:]).round(12),return_counts=True)
    # Group transverse sums; truncate negligible Fourier tails and report omitted mass.
    ix, it = np.where(ps>1.e-11)[0], np.where(pt>1.e-11)[0]
    weights = ps[ix,None]*pt[None,it]
    base = (p+1j*xi[ix,None])**2-beta*np.exp(1j*theta[None,it])
    vals = []
    for d in energy[0]:
        m = base+d/R
        k = R*abs(m)
        band = np.minimum(1,np.maximum(0,(k-8)/4))*np.minimum(1,np.maximum(0,(100-k)/10))
        vals.append([np.sum(weights*band**2),np.sum(weights*band/m).real,
                     np.sum(weights*band/m).imag])
    a,re,im = np.average(vals,axis=0,weights=energy[1])
    return dict(R=R,grid_factor=nf,transverse=mt,amp=amp,c=c,
                omitted=float(1-weights.sum()),band_mass=float(a),
                signed_pair=float(amp*re/R),imag_pair=float(amp*im/R))


def glue(n, M, seed):
    # The extended sheets are tested individually; the two central rows are
    # checked separately below for even and odd physical chain lengths.
    rng=np.random.default_rng(seed)
    nt,nj = 80,48
    steps=.65
    t=np.arange(nt)
    xip=(2*np.pi*np.fft.fftfreq(nt,steps))[:,None,None,None]
    th=(2*np.pi*np.fft.fftfreq(nj))[None,:,None,None]
    k=4*np.sin(np.pi*np.arange(M)/M)**2
    lam=(3+k[:,None]+k[None,:])[None,None,:,:]
    R,h=5.3,9.
    dims=(nt,nj,M,M)
    p=(.07*np.sin(2*np.pi*t/nt))[:,None,None,None]
    beta=(1.35+.12*np.cos(2*np.pi*np.arange(nj)/nj))[None,:,None,None]
    def der(a):
        return np.fft.ifft(1j*xip*np.fft.fft(a,axis=0),axis=0)
    def L(a):
        q=der(a)+p*a
        return der(q)+p*q+np.fft.ifftn(lam/R*np.fft.fftn(a,axes=(2,3)),axes=(2,3))-beta*np.roll(a,-1,axis=1)
    def norm(a): return float(np.linalg.norm(a))
    def loc(N):
        u=np.arange(N); centers=np.arange(0,N,N//4)
        z=np.stack([np.maximum(0,np.cos(2*np.pi*(u-i)/N))**2 for i in centers])
        return z/np.sqrt(np.sum(z*z,axis=0)),centers
    xt,tc=loc(nt); xj,jc=loc(nj)
    W=np.sqrt(.01+.85*(rng.random(dims)<.035))
    s=rng.normal(size=dims)
    y=np.zeros(dims,dtype=complex); low=y.copy(); comm=y.copy()
    source=W*s
    for wt,ct in zip(xt,tc):
        for wj,cj in zip(xj,jc):
            w=(wt[:,None]*wj[None,:])[:,:,None,None]
            m=(1j*xip+p[ct,0,0,0])**2+lam/R-beta[0,cj,0,0]*np.exp(1j*th)
            H=np.minimum(1,np.maximum(0,2-h*abs(m)))
            coef=np.fft.fftn(w*source)
            Gi=np.divide(1-H,m,out=np.zeros_like(m),where=abs(m)>1.e-14)
            yy=np.fft.ifftn(Gi*coef)
            y+=w*yy
            low-=w*np.fft.ifftn(H*coef)
            comm+=L(w*yy)-w*np.fft.ifftn(m*Gi*coef)
    ident=norm(L(y)-source-comm-low)/norm(source)
    drop=norm(L(y)-source-low)/norm(source)
    # Check the signs and support after zero extension of both physical halves.
    N=n+1; a=(N//2,(N+1)//2)
    b=[R*np.sqrt(2-np.arange(q)/n) for q in a]
    ws=[np.r_[np.cumprod(bi[:-1][::-1])[::-1],1.] for bi in b]
    wf=np.r_[ws[0],ws[1][::-1]]
    q=rng.normal(size=(N,M,M)); v=rng.uniform(0,1,(N,M,M))
    g=q*wf[:,None,None]
    kq=np.fft.ifftn(lam[0,0]*np.fft.fftn(q,axes=(1,2)),axes=(1,2)).real+v*q
    kq[1:]-=q[:-1]; kq[:-1]-=q[1:]; kq[[0,-1]]-=q[[0,-1]]
    dif=[]; lost=[]
    for side,ids in enumerate((np.arange(a[0]),np.arange(n,n-a[1],-1))):
        gg=g[ids]; bp=b[side]; end=g[(a[0] if side==0 else a[0]-1)]
        pr=np.fft.ifftn(lam[0,0]*np.fft.fftn(gg,axes=(1,2)),axes=(1,2)).real
        pr[:-1]-=bp[:-1,None,None]*gg[1:]
        rem=-v[ids]*gg
        rem[0]+=gg[0]
        rem[1:]+=gg[:-1]/bp[:-1,None,None]
        rem[-1]+=end
        exact=pr-(wf[:,None,None]*kq)[ids]
        dif.append(np.max(abs(exact-rem)/(1+abs(pr)+abs((wf[:,None,None]*kq)[ids]))))
        lost.append(norm(end))
    assert ident<1.e-11 and max(dif)<1.e-11
    return dict(n=n,M=M,seed=seed,glue_error=ident,drop_commutator=drop,
                scaled_low=norm(low)/norm(source),scaled_comm=norm(comm)/norm(source),
                weighted_pair=float(np.vdot(s,W*y).real/np.vdot(s,s)),
                edge_error=float(max(dif)),central_omission=max(lost))


if __name__=='__main__':
    print(json.dumps(dict(column=[col(R,20,3,nf,mt) for R,nf,mt in
                      [(32,8,12),(64,8,12),(128,8,12),(128,12,20),(256,8,16)]],
                      glue=[glue(11,4,9401),glue(12,5,9407)]),indent=2))
