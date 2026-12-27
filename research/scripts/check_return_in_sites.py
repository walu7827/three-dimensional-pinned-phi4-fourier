"""R116. Independent real-site tensor calculation of the closed, changed-wave loop."""
import json,itertools
import numpy as np
from check_section_response import layer
from check_shared_wave_returns import board

def run(n=1,m=2,rate=1.):
    K,e,c,H=layer(n,m);V=len(K);D=m*m;alpha=rate/n;I=np.eye(V);z=0*I
    d,v=np.linalg.eigh(H);S=np.block([[(v*d**-.5)@v.T,z],[z,I]])
    face=np.r_[np.ones(D),np.zeros((n-1)*D),np.ones(D)];sign=np.r_[np.ones(D),np.zeros((n-1)*D),-np.ones(D)]
    A=np.linalg.solve(S,np.block([[z,I],[-H,-np.diag(face)]])@S)
    q=S[:,:V];p=S[:,V:];dim=len(A)
    def solve(X,drift):
        vals,M=np.linalg.eig(drift);inv=np.linalg.inv(M);freq=0.;y=X
        for j in range(X.ndim):
            s=[1]*X.ndim;s[j]=dim;freq=freq+vals.reshape(s)
            y=np.moveaxis(np.tensordot(inv,y,axes=(1,j)),0,j)
        y=y*(alpha/(alpha-freq))
        for j in range(X.ndim):y=np.moveaxis(np.tensordot(M,y,axes=(1,j)),0,j)
        assert np.max(abs(y.imag))<2e-9
        return y.real
    def sym(x):
        return sum(x.transpose(i) for i in itertools.permutations(range(x.ndim)))/24
    def lift(g,up):
        cols=[q,q,q,g@p] if up else [q,q,p,g@q]
        return (-2*e if up else -6*e)*sym(np.einsum('ia,ja,ka,la->ijkl',*cols,optimize=True))
    def lower(F,up):
        cols=[q,q,q] if up else [q,q,p]
        a=np.einsum('ijkl,ia,ja,ka->la',F,*cols,optimize=True)@(p if up else q).T
        return (-24*e if up else -72*e)*(a+a.T)/2
    G=np.zeros_like(A);cuts=list(range(max(0,n//4),n-max(0,n//4)))
    for j in cuts:
        for h in range(D):
            i=j*D+h
            for b in [V+i,V+i+D]:
                for a,sg in [(i,1),(i+D,-1)]:
                    G[a,b]+=sg*np.sqrt(n)/(4*m*len(cuts));G[b,a]=G[a,b]
    U=np.diag(np.r_[np.zeros(V),-np.sqrt(n)/(2*m)*sign])
    right=solve(S@G@S,A.T);left=solve(S@U@S,A)
    F=np.fft.fft2(np.eye(D).reshape(m,m,D),axes=(0,1),norm='ortho').reshape(D,D)
    ks=np.arange(D);orb=np.minimum(ks,((- (ks//m))%m)*m+(-ks%m))
    projs=[np.kron(np.eye(2*(n+1)),(F[orb==a].conj().T@F[orb==a]).real) for a in sorted(set(orb))]
    rr=[solve(lower(solve(lift(P@right@P,True),A.T),False),A.T) for P in projs]
    ll=[lower(solve(lift(P@left@P,False),A),True) for P in projs]
    coeff=np.zeros(4)
    for k1,h,k2 in itertools.product(range(len(rr)),repeat=3):
        kind=0 if k1==h==k2 else 1 if (k1==h or k2==h) else 2 if k1!=k2 else 3
        P=projs[h];coeff[kind]+=2*np.sum((P@ll[k1]@P)*rr[k2])/alpha**4
    ref=board(n,m,rate)['fourth_coefficient_for_two_four_line_intervals']
    err=float(np.max(abs(coeff-ref)));assert err<1e-11,(coeff,ref)
    return dict(n=n,M=m,rate_times_n=rate,site=coeff.tolist(),wave=ref,max_error=err)
if __name__=='__main__':print(json.dumps([run(rate=r) for r in (.5,2.)],indent=2))
