"""The first quartic packet emitted by the original face source in the same-bath
Hartree reference. Exact finite dimensional covariance and two Wick contractions."""
import itertools,json
import numpy as np
from check_first_covariance import expm
from check_section_response import layer

def run(n,m):
    K,e,c,H=layer(n,m);L=len(K);E=np.eye(L);Z=0*E
    ix=np.arange(L).reshape(n+1,m*m);face=np.r_[ix[0],ix[-1]];sign=np.repeat([1.,-1.],m*m)
    G=np.zeros_like(E);G[face,face]=1
    A=np.block([[Z,E],[-H,-G]])
    cov=np.block([[np.linalg.inv(H),Z],[Z,E]])
    eye=np.eye(2*L);perms=np.array(list(itertools.permutations(range(4))))
    rows=[]
    for u in [0.,.5*n,n,2*n]:
        cross=cov@expm(u*A.T);parts=[]
        for m1 in (0,1,2):
            v0=v1=0.
            for i,l,j,k in zip(ix[0],ix[-1],ix[1],ix[-2]):
                for mirror in (False,True):
                    if mirror:i,l=l,i;j,k=k,j
                    # mirror spectator as well; for unequal species the antisymmetric pair
                    # is evaluated first and its mirror-odd part retained below.
                    for a,b,sgn in [(i,l,1),(l,i,-1)]:
                        legs=np.stack([eye[L+b],np.r_[H[a],np.zeros(L)],eye[j+L*(m1>=1)],eye[k+L*(m1>=2)]])
                        raw=legs@cross
                        qq=raw[:,face];pp=raw[:,face+L]
                        v=6*sum(pp[t]*np.prod(np.delete(qq,t,axis=0),axis=0) for t in range(4))
                        perm=sum(np.prod(np.stack([pp[r] if z==0 else qq[r] for r,z in enumerate(p)]),axis=0) for p in perms)
                        fac=(1-2*mirror)*sgn*e/(2*m*m)
                        v0+=fac*(v@sign);v1+=fac*(perm@sign)
            assert abs(v0-v1)<2e-12
            if not u:assert abs(v0)<1e-17
            parts.append(v0)
        rows.append(dict(time=u,position_position=parts[0],momentum_position=parts[1],momentum_momentum=parts[2]))
    assert max(abs(a['momentum_position']) for a in rows)>1e-14
    return dict(n=n,M=m,epsilon=e,rows=rows)
if __name__=='__main__':print(json.dumps([run(3,2),run(5,3),run(7,3)],indent=2))
