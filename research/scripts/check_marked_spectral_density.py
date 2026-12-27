"""Axial spectral measure of the stationary, open Hartree slab.
Check both band edges and the two independent transfer representations. The
frequency grids include narrow modal peaks; sampled maxima are lower bounds."""
import json
import numpy as np

def run(n,m):
    N=n+1
    eye=np.eye(N);F=eye[:,[0,-1]];P=F@F.T
    L=np.diff(eye,axis=0).T@np.diff(eye,axis=0)
    q=2*np.pi*np.arange(m)/m
    mass,count=np.unique(np.round(5-2*np.cos(q[:,None])-2*np.cos(q),12),return_counts=True)
    e=n**-.5;c=np.full(N,.2);c_inf=.2
    for _ in range(140):
        new=sum(w*np.diag(np.linalg.inv(L+v*eye+np.diag(3*e*c))) for v,w in zip(mass,count))/m**2
        b=mass+3*e*c_inf
        # Axial diagonal of the infinite chain for each discrete transverse channel.
        inf_new=sum(count/np.sqrt(b*(b+4)))/m**2
        if max(np.max(abs(c-new)),abs(c_inf-inf_new))<3e-14: break
        c=(c+new)/2;c_inf=(c_inf+inf_new)/2
    res=[];transfer=0.;diag=0.;maxratio=0.;full=0.
    for base in mass:
        d=base+3*e*c_inf;K=L+base*eye+np.diag(3*e*c)
        lam,V=np.linalg.eigh(K);w0=np.sqrt(lam)
        width=np.sum((V.T@F)**2,axis=1)/2
        ws=np.unique(np.r_[0.,np.linspace(.3,4.3,59),(w0[:,None]+width[:,None]*np.array([-1.,-.25,0.,.25,1.])).ravel()])
        A=np.block([[0*eye,eye],[-K,-P]])
        G=np.vstack((F*0,F))
        sel=[(a,(lam>=d+2*a*a)&(lam<=d+4-2*a*a)) for a in sorted(set([1/np.sqrt(N),min(.7,2/np.sqrt(N)),.7]))]
        ranks=[int(np.sum(~good)) for a,good in sel]
        for a,good in sel:
            diag=max(diag,np.max(np.sum(V[:,~good]**2,axis=1))/a)
        for ix,w in enumerate(ws):
            Y=np.linalg.solve(K-w*w*eye+1j*w*P,F)
            if ix in (0,len(ws)//3,len(ws)-1):
                X=np.linalg.solve(1j*w*np.eye(2*N)-A,G)
                transfer=max(transfer,np.max(abs(X-np.vstack([Y,1j*w*Y]))))
            full=max(full,(1+w*w)*np.linalg.norm(Y,ord=2)**2)
            for a,good in sel:
                vv=(1+w*w)*np.linalg.norm(V[:,good].T@Y,ord=2)**2 if np.any(good) else 0.
                maxratio=max(maxratio,vv*a*a/N)
        res.append(ranks)
    assert transfer<2e-8 and np.isfinite(maxratio)
    return dict(n=n,M=m,epsilon=e,transverse_masses=len(mass),min_bad_rank=np.min(res,axis=0).tolist(),
        max_bad_rank=np.max(res,axis=0).tolist(),max_bad_diagonal_over_a=float(diag),
        max_good_phase_density_times_a2_over_N=float(maxratio),max_full_phase_density=float(full),
        independent_phase_resolvent_error=float(transfer))
if __name__=='__main__': print(json.dumps([run(*s) for s in [(8,4),(16,8),(31,9),(48,12)]],indent=2))
