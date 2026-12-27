"""R119. Exact polynomial operations and transfer quadrature in a genuine
one-column anharmonic Gibbs slab. Compress both sorts of tests at once."""
import json,math,functools
import numpy as np
from collections import defaultdict
def run(n,e,order,analyze=None):
    N=n+1;D=2*N;unit=[1<<(5*i) for i in range(D)]
    q=[{z:1.} for z in unit[:N]];p=[{z:1.} for z in unit[N:]]
    one={0:1.}
    def plus(*terms):
        r=defaultdict(float)
        for a,c in terms:
            for z,v in a.items():r[z]+=c*v
        return {z:v for z,v in r.items() if v}
    def mult(a,b):return plus(*[({z+t:v*w},1) for z,v in a.items() for t,w in b.items()])
    def deriv(a,i):return {z-unit[i]:v*((z>>(5*i))&31) for z,v in a.items() if (z>>(5*i))&31}
    K=np.eye(N)+np.diff(np.eye(N),axis=0).T@np.diff(np.eye(N),axis=0)
    force=[plus(*[(q[j],K[i,j]) for j in range(N)],(mult(q[i],mult(q[i],q[i])),e)) for i in range(N)]
    def OU(f):return plus(*[(plus((mult(p[i],deriv(f,N+i)),1),(deriv(deriv(f,N+i),N+i),-1)),1) for i in (0,n)])
    def T(f):return plus(*[(mult(p[i],deriv(f,i)),-1) for i in range(N)],
                   *[(mult(force[i],deriv(f,i+N)),1) for i in range(N)],(OU(f),1))
    x,w=np.polynomial.hermite.hermgauss(order);x*=2**.5;w*=np.exp(-e*x**4/4)
    bond=np.exp(-.5*(x[:,None]-x)**2);weights=[w*x**i for i in range(19)]
    @functools.lru_cache(None)
    def pos(z):
        v=weights[z&31]
        for i in range(1,N):v=(v@bond)*weights[(z>>(5*i))&31]
        return v.sum()
    @functools.lru_cache(None)
    def moment(z):
        h=z>>(5*N);f=1.
        for _ in range(N):
            k=h&31;h>>=5
            if k%2:return 0.
            f*=math.prod(range(1,k,2))
        return f*pos(z%unit[N])/pos(0)
    def pair(a,b):return sum(v*w*moment(z+t) for z,v in a.items() for t,w in b.items())
    def mirror(f):
        out={}
        for z,h in f.items():
            y=sum(((z>>(5*i))&31)*unit[(i//N+1)*N-1-i%N] for i in range(D));out[y]=h
        return out
    odd=lambda f:plus((f,1),(mirror(f),-1))
    if analyze is not None:return analyze(q,p,one,odd,mult,plus,unit,pair,T)
    R=[];sk=[]
    for i in range(2,n-1):
        for j in range(i+1,n-1):
            if (i,j)>(n-j,n-i):continue
            om=np.zeros((N,N));om[i,j]=1;om[j,i]=-1;om=om-om[::-1,::-1]
            sk.append(om);R.append(plus(*[(mult(p[i],force[j]),om[i,j]) for i,j in zip(*np.nonzero(om))]))
    rot=len(R);Fq=[odd(mult(q[0],q[1])),odd(mult(q[2],q[2]))];F=Fq+R;G=list(map(T,F));L=len(F)
    def hess(i,j):return plus((one,K[i,j]),(mult(q[i],q[i]),3*e*(i==j)))
    err=0.
    top_error=0.
    for om,g,frot in zip(sk,G[len(Fq):],R):
        direct=plus(*[(mult(mult(p[i],p[k]),hess(j,k)),-om[i,j]) for i,j in zip(*np.nonzero(om)) for k in range(N)])
        assert not plus((direct,1),(g,-1))
        assert not OU(g)
        six={k:c for k,c in T(g).items() if sum((k>>(5*j))&31 for j in range(D))==6}
        formula=plus(*[(mult(mult(p[i],mult(q[j],mult(q[j],q[j]))),plus((mult(q[j],q[j]),1),(mult(q[i],q[i]),-1))),
                         -3*e**2*om[i,j]) for i,j in zip(*np.nonzero(om))])
        top_error=max(top_error,max(map(abs,plus((six,1),(formula,-1)).values()),default=0.))
        err=max(err,top_error)
        bar=K+np.diag([3*e*moment(2*unit[i]) for i in range(N)])
        gap=np.linalg.norm(om@bar-bar@om)**2/2
        for i,j in zip(*np.nonzero(om)):
            d=plus((mult(q[i],q[i]),1),(mult(q[j],q[j]),-1))
            gap+=4.5*e*e*om[i,j]**2*(pair(d,d)-pair(d,one)**2)
            bondj=plus((mult(plus((q[j],1),(q[i],-1)),plus((p[i],1),(p[j],1))),-.5))
            err=max(err,abs(pair(frot,bondj)+om[i,j]))
        err=max(err,abs(pair(g,g)-gap))
    B=plus((mult(p[0],p[0]),.5),(mult(p[n],p[n]),-.5))
    basis=F+G+[B]+[T(x) for x in G]
    for i in range(N):
        for j in range(i,N):
            for h in [mult(q[i],q[j]),mult(p[i],p[j]),mult(p[i],q[j]),mult(q[i],p[j])]:
                m=odd(h)
                if m and m not in basis:basis.append(m)
    # Incremental orthogonalization, keeping F and TF first, in the Gram metric.
    gram=np.array([[pair(a,b) for b in basis] for a in basis]);Tb=list(map(T,basis))
    weak=np.array([[pair(a,b) for b in Tb] for a in basis]);ob=list(map(OU,basis))
    drag=np.array([[pair(a,b) for b in ob] for a in basis]);Q=[];E=np.eye(len(basis))
    for col in E:
        v=col.copy()
        if Q:
            base=np.array(Q).T
            for _ in range(2):v-=base@(base.T@gram@v)
        size=v@gram@v
        if size>1e-12*max(1,col@gram@col):Q.append(v/np.sqrt(size))
    Q=np.array(Q).T;A=Q.T@weak@Q;Du=Q.T@drag@Q;P=len(A);b=Q.T@gram[:,2*L]
    err=max(err,np.linalg.norm(Q.T@gram@Q-np.eye(P)),np.linalg.norm((A+A.T)/2-Du,2),np.linalg.norm(b[:2*L]))
    nor=P-2*L;rest=slice(2*L,None);v=A[L:2*L,:L];W=np.linalg.inv(v.T)
    H=A-Du;C=H[rest,L:2*L]@W;E0=Du[rest,L:2*L]@W
    S=W.T@A[L:2*L,L:2*L]@W;M=W.T@W;T0=A[rest,rest];src=b[rest];oddsource=C[:,len(Fq):]
    rows=[]
    for z in (.001,.02,.1):
        bare=T0+z*np.eye(nor)
        hz=np.eye(L)+z*S+z*z*M
        exact=bare+z*(C+E0)@np.linalg.solve(hz,(C-E0).T)
        val=src@np.linalg.solve(exact,src);full=b@np.linalg.solve(A+z*np.eye(P),b)
        base=np.linalg.solve(bare,src);y=oddsource.T@base;ss=oddsource.T@np.linalg.solve(bare,oddsource)
        slope=z*y@np.linalg.solve(np.eye(rot)+z*ss,y)
        with_odd=src@np.linalg.solve(bare+z*oddsource@oddsource.T,src)
        err=max(err,abs(full-val),abs(with_odd-src@base-slope),np.linalg.norm(ss-ss.T))
        rows.append(dict(z=z,original=float(full),exact_compression=float(val),odd_increment=float(slope)))
    assert err<3e-7,(n,order,e,err)
    return dict(n=n,M=1,eps=e,order=order,dimension=P,rotations=rot,sixth_coefficient_error=float(top_error),max_error=float(err),rows=rows,
                bath_cross_norm=float(np.linalg.norm(E0)),offdiagonal_between_gradient_and_rotation=float(np.linalg.norm(S[:len(Fq),len(Fq):])))
if __name__=='__main__':print(json.dumps([run(6,.2,96),run(6,.2,128),run(7,.35,144)],indent=2))
