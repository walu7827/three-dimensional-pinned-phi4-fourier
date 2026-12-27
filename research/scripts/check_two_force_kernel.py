"""R115. Two prescribed force insertions with a harmonic four-line middle.
Exponentially averaged outside waits are exact finite Lyapunov matrices.
Middle durations are fixed. Full Fourier Wick contraction is checked in site space.
"""
import json,itertools
import numpy as np
from check_first_covariance import expm
from check_transverse_recursions import incidence

def board(n,m,rate):
    N=n+1;D=m*m;e=n**-.5;alpha=rate/n;I=np.eye(N);eye=np.eye(2*N);Z=0*I
    bare=I+np.diff(I,axis=0).T@np.diff(I,axis=0)
    disp=4*np.sin(np.pi*np.arange(m)/m)**2
    bare=bare[None]+(disp[:,None]+disp).ravel()[:,None,None]*I
    c=np.diagonal(np.linalg.inv(bare),axis1=1,axis2=2).mean(0)
    for _ in range(100):
        H=bare+3*e*np.diag(c)
        c=np.diagonal(np.linalg.inv(H),axis1=1,axis2=2).mean(0)
    bat=np.diag(np.r_[1.,np.zeros(N-2),1.]);sg=np.r_[1.,np.zeros(N-2),-1.]
    u=np.diag(np.r_[np.zeros(N),-np.sqrt(n)/(2*m)*sg]);j=0*eye
    cuts=list(range(max(0,n//4),n-max(0,n//4)))
    for a in cuts:
        for h in (a+N,a+N+1):
            for i,s in [(a,1),(a+1,-1)]:
                j[h,i]+=s*np.sqrt(n)/(4*m*len(cuts));j[i,h]=j[h,i]
    def res(A,G):
        V=np.linalg.inv(eye-(A-alpha/2*eye)/8);R=2*V-eye;Y=alpha/4*V.T@G@V
        for _ in range(80):
            if np.linalg.norm(R,np.inf)<1.e-14:break
            Y+=R.T@Y@R;R=R@R
        else:raise ValueError('Lyapunov tail')
        return (Y+Y.T)/2
    x=np.arange(D)//m;y=np.arange(D)%m
    a,b,c=np.indices((D,D,D)).reshape(3,-1);l=((-x[a]-x[b]-x[c])%m)*m+(-y[a]-y[b]-y[c])%m
    ks=[a,b,c,l];neg=(-x%m)*m+(-y%m)
    eq=lambda v,w:(v==w)|(v==neg[w])
    pair=np.logical_or.reduce([eq(ks[i],ks[jj]) for i in range(4) for jj in range(i)])
    orbit=np.logical_and.reduce([eq(v,l) for v in ks[:3]])
    counts=[sum(len(row[jj][0]) for row in incidence(m)) for jj in range(2)]
    assert counts==[int(pair.sum()),int(orbit.sum())]
    rows=[];defect=0.
    for d1,d2 in ((1,-1),(-1,1)):
        cc=np.zeros((3,2,N,N,D))
        for k in range(D):
            A1=np.block([[Z,d1*I],[-d1*H[k],-bat]])
            A2=np.block([[Z,d2*I],[-d2*H[k],-bat]])
            rev=A1.copy();rev[:N,N:]*=-1;rev[N:,:N]*=-1
            S=np.block([[np.linalg.inv(H[k]),Z],[Z,I]])
            L=res(rev,u);R=res(A2,j)
            mid=expm(.61*n*A2)@expm(.37*n*A1)
            cov=S@mid.T
            for i,F in enumerate([eye[:,:N],eye[:,N:],L@S[:,:N]]):
                for jj,G in enumerate([eye[:,:N],R[:,N:]]):
                    cc[i,jj,:,:,k]=F.T@cov@G
        # Left lines q,q,p,Lb and right lines q,q,q,Re_p.
        coef=12*e**2*d1*d2;left=[0,0,1,2];right=[0,0,0,1]
        data=np.zeros(3);real=0.
        space=np.fft.ifft2(cc.reshape(3,2,N,N,m,m),axes=(-2,-1)).real
        for perm in itertools.permutations(range(4)):
            real+=np.prod([space[left[h],right[perm[h]]] for h in range(4)],axis=0).sum()
        for i in range(N):
            for jj in range(N):
                grid=np.zeros(len(a))
                for h in range(4):
                    grid+=6*np.prod([cc[left[g],int(h==g),i,jj,ks[g]] for g in range(4)],axis=0)
                data+=np.array([grid.sum(),grid[pair].sum(),grid[orbit].sum()])
        data*=coef/D**2;real*=coef*D
        defect=max(defect,float(abs(real-data[0])))
        rows.append(dict(directions=[d1,d2],full_site=float(real),fourier_full_pair_orbit=data.tolist()))
    defect=max(defect,float(np.max(abs(np.array(rows[0]['fourier_full_pair_orbit'])+rows[1]['fourier_full_pair_orbit']))))
    assert defect<2.e-11,defect
    return dict(n=n,M=m,rate_times_n=rate,middle_physical=[.37*n,.61*n],rows=rows,max_error=defect)
if __name__=='__main__':
    print(json.dumps([board(n,m,r) for n,m in [(3,3),(4,4),(5,5)] for r in [.5,2.]],indent=2))
