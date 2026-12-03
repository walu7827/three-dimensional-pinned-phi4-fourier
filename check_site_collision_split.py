"""R117. Compare physical-site Wick products and explicit fourth tensors;
test the zero direct channel between genuinely different transverse orbits."""
import json,itertools
import numpy as np
from check_section_response import layer
from check_first_covariance import expm
def run(n,m,seed,explicit):
    _,eps,_,H=layer(n,m);v=len(H);D=m*m;I=np.eye(v);z=0*I
    d,V=np.linalg.eigh(H);S=np.block([[(V*d**-.5)@V.T,z],[z,I]])
    face=np.r_[np.ones(D),np.zeros((n-1)*D),np.ones(D)]
    drift=np.linalg.solve(S,np.block([[z,I],[-H,-np.diag(face)]])@S)
    q,p=S[:,:v],S[:,v:];rng=np.random.default_rng(seed)
    fft=np.fft.fft2(np.eye(D).reshape(m,m,D),axes=(0,1),norm='ortho').reshape(D,D)
    ks=np.arange(D);orb=np.minimum(ks,((- (ks//m))%m)*m+(-ks%m))
    def sample(label):
        a=rng.normal(size=(2*(n+1),2*(n+1)));a=(a+a.T)/2
        f=fft[orb==label];x=np.kron(a,(f.conj().T@f).real)
        return x/np.linalg.norm(x)
    def tensor(cols):
        t=np.einsum('ia,ja,ka,la->ijkl',*cols,optimize=True)
        return sum(t.transpose(a) for a in itertools.permutations(range(4)))/24
    rows=[];err=0.
    for h,k in [(0,0),(0,1),(1,1)]:
        g,t=sample(h),sample(k)
        for u in (.31,1.,1.9):
            F=expm(n*u*drift.T);x=F@q;y=F@(t@p);w=g@q
            qq=q.T@x;pq=p.T@x;free=w.T@x
            direct=6*np.sum(qq**2*pq*(w.T@y))
            exch=np.sum((6*qq**2*(p.T@y)+12*qq*pq*(q.T@y))*free)
            direct*=12*eps**2;exch*=12*eps**2
            if explicit:
                total=24*12*eps**2*np.vdot(tensor([q,q,p,w]),tensor([x,x,x,y]))
                err=max(err,abs(total-direct-exch))
            if h!=k:err=max(err,abs(direct))
            rows.append(dict(labels=[h,k],physical_time=n*u,direct=float(direct),exchange=float(exch)))
    assert err<8e-13,err
    return dict(n=n,M=m,seed=seed,explicit_full_tensor=explicit,rows=rows,max_error=float(err))
if __name__=='__main__':print(json.dumps([run(1,2,1171,True),run(2,2,1172,True),run(5,4,1173,False)],indent=2))
