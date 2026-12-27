"""Per-mode first Hartree insertion. Direct double time integral of the Wick
pairing versus the integrated-by-parts formula. Gaussian reference only."""
import json
import numpy as np
from numpy.polynomial.legendre import leggauss

def case(n,m):
    eps=1/np.sqrt(n);D=m*m;N=n+1;sg=np.array([1,-1])
    a=np.arange(m);u=np.round((5-2*np.cos(2*np.pi*a/m)[:,None]-2*np.cos(2*np.pi*a/m)[None,:]).ravel(),12)
    ms,idx,counts=np.unique(u,return_inverse=True,return_counts=True)
    path=np.diff(np.eye(N),axis=0);base=path.T@path;E=np.eye(N)
    c=np.zeros(N)
    for _ in range(100):
        v=sum(h*np.diag(np.linalg.inv(base+g*E+np.diag(3*eps*c))) for g,h in zip(ms,counts))/D
        if np.max(abs(v-c))<1e-14:break
        c=v
    O=np.zeros_like(E);fr=np.diag([1]+[0]*(N-2)+[1]);modes=[]
    for g in ms:
        K=base+g*E+np.diag(3*eps*c);C=np.linalg.inv(K);H=np.block([[O,E],[-K,-fr]])
        w,S=np.linalg.eig(H);S1=np.linalg.inv(S)
        # For each time: evolved covariance column q_i, initial p_i impulse.
        b=S[[N,-1],:]; y=S1[:,:N]@C; v=S1[:,N:]
        modes.append((w,b,y,v))
    def arrays(ts):
        xs=[];ds=[]
        for w,b,y,v in modes:
            z=np.exp(np.outer(ts,w))[:,None,:]*b[None,:,:]
            Y=(z@y).real;V=(z@v).real
            xs.append(np.einsum('tai,a->ti',Y**2,sg));ds.append(np.einsum('tai,a->ti',Y*V,sg))
        return np.array(xs),np.array(ds)
    def integrate(T,order):
        s,w=leggauss(order);s=(1+s)/2;w=w/2;r=T*s;u=(T-r[:,None])*s
        x,_=arrays(r);y,d=arrays(u.ravel())
        y=y.reshape(len(ms),order,order,N);d=d.reshape(y.shape)
        wt=(T*w*(T-r))[:,None]*w;tri=1-(r[:,None]+u)/T
        # Sum over transverse origin M² cancels the normalization M⁻². Each
        # modal direction still occurs with its separate mass D⁻¹.
        den=eps/D**2
        byparts=-1.5*den/T*np.einsum('eri,f r s i,rs->ef',x,y,wt,optimize=True)
        direct=3*den*np.einsum('eri,f r s i,rs->ef',x,d,wt*tri,optimize=True)
        return direct,byparts
    ans=[]
    for T in (n/2,n,2*n):
        p,b=integrate(T,max(48,6*n));ph,bh=integrate(T,max(64,8*n))
        err=np.max(abs(ph-bh));asym=np.max(abs(bh-bh.T))
        full=float(counts@bh@counts);diag=float(np.dot(counts,np.diag(bh)))
        # Bound using energy integral and (C_H)_ii <= 1 in both channels.
        ub=3*eps*N/(8*T*D**2)
        assert err<2e-12 and asym<2e-12 and np.max(abs(bh))<=ub+1e-13
        ans.append(dict(time=T,full_net_heat_derivative=full,diagonal_only=diag,max_entry=float(np.max(abs(bh))),entry_upper=ub,direct_minus_parts=float(err),order_change=float(np.max(abs(b-bh))),transpose_error=float(asym)))
    return dict(n=n,M=m,eps=eps,mass_classes=len(ms),rows=ans)
if __name__=='__main__':print(json.dumps([case(5,4),case(7,6),case(8,8)],indent=2))
