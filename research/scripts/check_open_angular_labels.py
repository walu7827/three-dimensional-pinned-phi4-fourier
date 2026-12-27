"""Open axial Hartree propagators; site and transverse-mode contractions of
the connected four-leg part of the first heat response (Gaussian fixture)."""
import json,numpy as np
from check_section_response import layer

def case(n,m,t,s):
    K,eps,c,H=layer(n,m);D=m*m;N=n+1;L=N*D;C=np.linalg.inv(H);I=np.arange(1,n-1)
    face=np.r_[:D,n*D:L];eta=np.r_[np.ones(D),-np.ones(D)]
    fr=np.diag(np.isin(np.arange(L),face).astype(float))
    A=np.block([[0*K,np.eye(L)],[-H,-fr]])
    # A matrix Taylor series after scaling avoids modal degeneracies.
    def E(t):
        x=A*t/64;r=np.eye(2*L);z=r
        for j in range(1,25):z=z@x/j;r=r+z
        for j in range(6):r=r@r
        return r
    u=E(t-s);x=E(s)[:L,:L];y=u[L+face,L:].T@(eta[:,None]*E(t)[L+face,:L])
    def ix(i):return i*D
    R=np.zeros((len(I),len(I)));v=np.zeros(len(I))
    for row,j in enumerate(I):
        jj=ix(j);jk=ix(j+1)
        for col,i in enumerate(I):
            lo,hi=ix(i),ix(i+1)
            for a,b,sign in [(hi,lo,1),(lo,hi,-1)]:
                if a not in (jj,jk):continue
                z=.5*sign*(C[jj,b]-C[jk,b]);R[row,col]+=z;v[row]+=3*C[b,b]*z
    w=np.linalg.solve(R,v)
    k=np.array(np.unravel_index(np.arange(D),(m,m))).T
    a,b,d=np.indices((D,D,D));kl=(-k[a]-k[b]-k[d])%m;e=kl[...,0]*m+kl[...,1]
    def series(p,q,r,v):
        direct=np.sum(p*q*r*v)
        hats=[np.fft.fft2(f.reshape(m,m)).ravel() for f in (p,q,r,v)]
        grid=(hats[0][a]*hats[1][b]*hats[2][d]*hats[3][e]).real/D**3
        one=a==b;two=one&(b==d)
        return np.array([direct,grid.sum(),grid[one].sum(),grid[two].sum()])
    raw=np.zeros(4);absolute=[]
    for idx,j in enumerate(I):
        for l0,r0,sign in [(ix(j+1),ix(j),1),(ix(j),ix(j+1),-1)]:
            l=K[l0].copy();l[l0]+=eps*w[idx];ly=y@(C@l);lx=x@(C@l)
            ry=y@C[:,r0];rx=x@C[:,r0]
            for h in range(N):
                cut=slice(ix(h),ix(h+1));rr=rx[cut]
                z=6*sign*(series(ly[cut],rr,rr,rr)+3*series(lx[cut],ry[cut],rr,rr))
                # initial source eps/(2M), insertion -eps/M; D translates
                raw-=eps**2/2*z;absolute.append(abs(z))
    assert abs(raw[0]-raw[1])<1e-12
    return dict(n=n,M=m,time=t,insert=s,eps=eps,values=raw.tolist(),
                columns=['sites','all_labels','first_pair_equal','first_three_equal'],
                pointwise_relative_check=abs(raw[0]-raw[1])/max(1e-15,abs(raw[0])))
if __name__=='__main__':print(json.dumps([case(5,2,3.5,1.3),case(5,3,3.5,1.3),case(7,3,5.,2.),case(5,4,3.5,1.3)],indent=2))
