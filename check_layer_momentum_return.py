"""True position Gibbs quadrature on 3/4 layers, single column.
Polynomial heat tests through degree six; finite matrices, not the infinite-degree DC."""
import itertools, functools, json, math
import numpy as np

def powers(N,d):
    out=[]
    for j in range(d+1):
        for s in itertools.combinations_with_replacement(range(N),j):out.append(tuple(s.count(i) for i in range(N)))
    return out

def model(N,e,order,d=6,*,added_pin=None):
    xp,w=np.polynomial.hermite.hermgauss(order);xp*=np.sqrt(2);w*=np.exp(-e*xp**4/4)
    vec=xp[None,:]**np.arange(2*d+1)[:,None]*w
    kern=np.exp(-.5*(xp[:,None]-xp)**2)
    site=None if added_pin is None else np.exp(-.5*np.asarray(added_pin)[:,None]*xp[None,:]**2)
    @functools.lru_cache(None)
    def col(a):
        v=vec[a[-1]] if site is None else vec[a[-1]]*site[len(a)-1]
        if len(a)==1:return v
        return (col(a[:-1])@kern)*v
    norm=col((0,)*N).sum()
    @functools.lru_cache(None)
    def mu(a):
        if sum(a)%2:return 0.
        return col(a).sum()/norm
    q=powers(N,d);idx={a:j for j,a in enumerate(q)}
    G=np.array([[mu(tuple(x+y for x,y in zip(a,b))) for a in q] for b in q]);ch=np.linalg.cholesky(G);C=np.linalg.inv(ch).T
    deriv=[]
    for i in range(N):
        raw=np.zeros_like(G)
        for j,a in enumerate(q):
            if a[i]:
                ar=list(a);ar[i]-=1;raw[idx[tuple(ar)],j]=a[i]
        deriv.append(ch.T@raw@C)
    pd=q;qs=np.array([sum(a) for a in q])
    states=[];groups={}
    for a in pd:
        qi=np.where(((qs+sum(a))%2==0)&(qs+sum(a)<=d)&(qs+sum(a)>0))[0]
        if len(qi):
            j=len(states);states.extend((a,l) for l in qi);groups[a]=(np.arange(j,j+len(qi)),qi)
    B=np.zeros((len(states),len(states)))
    for a,(jj,aj) in groups.items():
        for i,v in enumerate(a):
            if not v:continue
            h=list(a);h[i]-=1
            ii,bi=groups[tuple(h)]
            B[np.ix_(ii,jj)]+=np.sqrt(v)*deriv[i][np.ix_(aj,bi)].T
    s=np.array([a[0]+a[-1] for a,l in states]);p=np.array([a for a,l in states]);deg=np.array([sum(a)+qs[l] for a,l in states])
    b=np.array([((a[0]==2)-(a[-1]==2)) / np.sqrt(2) if sum(a)==2 and l==0 else 0. for a,l in states])
    return B-B.T+np.diag(s),p,deg,b

def solve(N,e,order):
    T,p,d,b=model(N,e,order);k=np.where(d<=4)[0];sl4=d==4;sl6=d==6;h=(-1.)**p.sum(1)
    up=np.where(sl6[:,None]&sl4[None,:],T,0)
    rows=[]
    for depth in range(2):
        shell=np.minimum(np.arange(N),N-1-np.arange(N))<=depth
        touch=p[:,shell].sum(1)>0
        W=up*touch[:,None]
        assert np.max(abs(W[:,~touch]),initial=0)<1e-10
        E=W-W.T;S=T-E;rows_z=[]
        for z in (0.,.08):
            def resol(A,x):return np.linalg.solve(A+z*np.eye(len(A)),x)
            x=resol(T,b);xp=resol(S,b);low=resol(T[np.ix_(k,k)],b[k])
            u=(up-W)[:,k]@low;direct=b@(x-xp)
            last=up*((~touch)[:,None]&touch[None,:]);xlast=resol(S-(last-last.T),b)
            more=float(b@(xp-xlast))
            identity=abs(b@xp-b[k]@low-(h*u)@resol(S,u))
            # One retained orientation of the first perturbation and the ordered correction
            linear=-(h*xp)@E@xp
            exact=-(h*x)@E@xp
            assert identity<1.e-10 and abs(direct-exact)<1e-11
            rows_z.append(dict(width=z,full_heat=float(.5-b@x),reduced_heat=float(.5-b@xp),pairing_change=float(direct),
                               last_shell_momentum_also_removed_change=more,first=float(linear),first_error=float(direct-linear),pure_six_error=float(identity)))
        rows.append(dict(depth=depth,dimension=len(b),rows=rows_z))
    return dict(layers=N,epsilon=e,order=order,values=rows)
if __name__=='__main__':print(json.dumps([solve(3,.25,70),solve(3,.25,94),solve(4,.35,90)],indent=2))
