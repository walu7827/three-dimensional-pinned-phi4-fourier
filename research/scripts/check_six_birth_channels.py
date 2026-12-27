"""Resolved Fourier labels and six actual Hartree lines. Compare explicit
permutations classified by local pairs against an independent permanent."""
import itertools,json,math
import numpy as np
from check_section_response import layer
from check_first_covariance import expm

def measure(n,m,key):
    rng=np.random.default_rng(key);N=n+1;D=m*m;eps=1/np.sqrt(n)
    K,e,c,H=layer(n,m);c=c.reshape(N,D)[:,0];path=np.diff(np.eye(N),axis=0);I=np.eye(N);Z=0*I;face=np.diag([1]+[0]*(N-2)+[1])
    ix=np.arange(D);mass=np.round(5-2*np.cos(2*np.pi*(ix//m)/m)-2*np.cos(2*np.pi*(ix%m)/m),12)
    neg=lambda k:(-(k//m)%m)*m+(-(k%m)%m)
    def minus(a,b,c):return ((a//m-b//m-c//m)%m)*m+(a%m-b%m-c%m)%m
    qp=[];transfer=[]
    for v in mass:
        L=path.T@path+v*I+np.diag(3*e*c);vals,V=np.linalg.eigh(L);S=np.block([[(V*vals**-.5)@V.T,Z],[Z,I]])
        A=np.linalg.solve(S,np.block([[Z,I],[-L,-face]])@S)
        qp.append(S[:,:N]);transfer.append(expm(.63*n*A.T))
    perms=np.array(list(itertools.permutations(range(6))));nu=np.sum(perms[:,:3]<3,axis=1)
    subsets=np.array(list(itertools.product((0,1),repeat=6)));sign=(-1.)**(6-subsets.sum(1))
    labels=([1,neg(1),m,neg(m)] if m>1 else [0,0,0,0])
    def exterior():
        vv=rng.normal(size=(4,2*N));vv/=np.linalg.norm(vv,axis=1)[:,None]
        data={}
        for j,parent in enumerate(labels):
            sp=[k for k in range(4) if k!=j];spect=tuple(labels[k] for k in sp)
            for x in range(D):
                for y in range(D):
                    tri=(x,y,minus(parent,x,y))
                    if tri!=tuple(sorted(tri)):continue
                    mult=math.factorial(3)/math.prod(math.factorial(tri.count(v)) for v in set(tri))
                    tag=tri+spect;hot=any(mass[u]==mass[v] for u in tri for v in spect)
                    coincide=any(u in (v,neg(v)) for u in tri for v in spect)
                    for i in range(N):
                        factors=[qp[k][:,i] for k in tri]+[vv[k] for k in sp]
                        data.setdefault(tuple(sorted(tag)),[]).append((tag,factors,hot,coincide,-eps/D*vv[j,N+i]*mult))
        return data
    left=exterior();right=exterior();tot=np.zeros((4,4));rcheck=0.;samples=0
    for tag in left.keys()&right.keys():
        for l,lf,lh,lc,lw in left[tag]:
            for r,rf,rh,rc,rw in right[tag]:
                # Symmetrized product: six! cancels its denominator for the
                # unnormalized degree-six Hermites, leaving the permanent.
                a=np.array([[lf[i]@transfer[r[j]]@rf[j] if l[i]==r[j] else 0. for j in range(6)] for i in range(6)])
                vals=(a[np.arange(6)[None],perms]).prod(1);s=np.bincount(nu,weights=vals,minlength=4)*lw*rw
                tot[0]+=s;tot[1]+=s*rh;tot[2]+=s*(rh and lh);tot[3]+=s*rc
                if samples%23==0:
                    ryser=np.sum(sign*np.prod(subsets@a.T,axis=1))
                    rcheck=max(rcheck,abs(ryser-vals.sum()))
                samples+=1
    assert rcheck<2e-12
    return dict(n=n,M=m,seed=key,time=.63*n,external_labels=labels,contractions=samples,unmarked_and_marked_by_nu=tot.tolist(),permanent_error=rcheck)
def occupancy(m):
    a=np.arange(m);v=np.sort((5-2*np.cos(2*np.pi*a/m)[:,None]-2*np.cos(2*np.pi*a/m)[None]).ravel())
    w=1/m;high=np.searchsorted(v,v+w+1e-12,side='right');peak=int(max(high-np.arange(len(v))))
    exact=max(np.unique(np.round(v,11),return_counts=True)[1]);assert exact<=2*m
    return dict(M=m,exact_max=int(exact),width=w,peak_in_interval=peak,peak_fraction=peak/m**2)
if __name__=='__main__':print(json.dumps(dict(six_lines=[measure(1,m,12810+m) for m in [1,2,3]],windows=[occupancy(m) for m in [16,32,64,127,128,256]]),indent=2))
