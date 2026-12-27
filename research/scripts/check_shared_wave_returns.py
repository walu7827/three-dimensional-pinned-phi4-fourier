"""R116. Exact two-quartic-interval Taylor coefficient, harmonic middle waits.
Real inversion-even quadratic coordinates; ordered Fourier tuples are
symmetrised with their actual multiplicity. No time grid is used.
"""
import itertools,math,json,functools
import numpy as np

def board(n,m,rate,triangle=False,analyze=None):
    N=n+1;D=m*m;L=2*N;eps=n**-.5;alpha=rate/n
    I=np.eye(N);Z=0*I;eye=np.eye(L);ix=np.arange(D)
    neg=((- (ix//m))%m)*m+(-(ix%m))%m
    orb=np.minimum(ix,neg);labels=sorted(set(orb));where={k:i for i,k in enumerate(labels)}
    base=I+np.diff(I,axis=0).T@np.diff(I,axis=0)
    d=4*np.sin(np.pi*np.arange(m)/m)**2
    Ks=base[None]+(d[:,None]+d).ravel()[:,None,None]*I
    c=np.diagonal(np.linalg.inv(Ks),axis1=1,axis2=2).mean(0)
    for _ in range(120):
        H=Ks+np.diag(3*eps*c)
        c=np.diagonal(np.linalg.inv(H),axis1=1,axis2=2).mean(0)
    basis=[]
    for i in range(L):
        for j in range(i,L):
            a=np.zeros((L,L));a[i,j]=a[j,i]=1 if i==j else 1/np.sqrt(2)
            basis.append(a)
    B=np.array(basis);dim=len(B);K=len(labels);sg=np.r_[1.,np.zeros(N-2),-1.]
    G=np.zeros((L,L));cuts=list(range(max(0,n//4),n-max(0,n//4)))
    for j in cuts:
        for a in (j+N,j+N+1):
            for i,sign in ((j,1.),(j+1,-1.)):
                G[i,a]+=np.sqrt(n)*sign/(4*m*len(cuts));G[a,i]=G[i,a]
    M0=np.diag(np.r_[np.zeros(N),-sg*np.sqrt(n)/(2*m)])
    params={};methods={};RR=[];ll=[];xx=[];gener=[];charges=[];err=0.
    for key in labels:
        eig,Q=np.linalg.eigh(H[key]);sq=np.block([[(Q*eig**-.5)@Q.T,Z],[Z,I]])
        A=np.linalg.solve(sq,np.block([[Z,I],[-H[key],-np.diag(abs(sg))]])@sq)
        mult=int((orb==key).sum());bb=B/np.sqrt(2*mult)
        vals,vec=np.linalg.eig(A.T);iv=np.linalg.inv(vec)
        params[key]=(sq,bb);methods[key]=(A.T,vals,vec,iv)
        T=np.einsum('aij,bij->ab',B,np.array([A.T@g+g@A for g in B]))
        R=alpha*np.linalg.solve(alpha*np.eye(dim)-T,np.eye(dim));RR.append(R)
        coord=lambda g:np.sqrt(2*mult)*np.einsum('aij,ij->a',B,sq@g@sq)
        xx.append(R@coord(G));ll.append(R.T@coord(M0));gener.append(T);charges.append(coord(M0))
    def leg(X,A,j):
        return np.moveaxis(np.tensordot(A,X,axes=(1,j)),0,j)
    def wave(t,mode):
        # Symmetric coefficient tensors in the harmonic Wick basis.
        active=sorted(set(int(orb[g]) for g in t))
        blocks={a:np.zeros((L,L,L,L,dim)) for a in active}
        for s in range(4):
            key=int(orb[t[s]]);_,bb=params[key]
            for j in range(N):
                q=[params[int(orb[g])][0][:,j] for g in t];p=eye[:,N+j]
                der=bb@(p if mode=='up' else q[s])
                choices=[None] if mode=='up' else [h for h in range(4) if h!=s]
                for pos in choices:
                    f=q.copy()
                    if pos is not None:f[pos]=p
                    f[s]=der.T;ids=['i','j','k','l'];ids[s]+='a'
                    blocks[key]+=-eps/(2*D)*np.einsum(','.join(ids)+'->ijkla',*f,optimize=False)
        return blocks
    out=np.zeros((K,dim,K,dim));generic=0*out;tuples=0
    for t in itertools.combinations_with_replacement(range(D),4):
        if sum(i//m for i in t)%m or sum(i%m for i in t)%m:continue
        tuples+=1;active=sorted(set(int(orb[g]) for g in t))
        u=wave(t,'up');v=wave(t,'down');b=np.concatenate([u[k] for k in active],axis=-1);y=b
        lam=np.zeros((L,)*4,complex)
        for j,k0 in enumerate(t):
            A,d,V,E=methods[int(orb[k0])];shape=[1]*4;shape[j]=L;lam+=d.reshape(shape);y=leg(y,E,j)
        y=y*(np.exp(.31*n*lam) if triangle else alpha/(alpha-lam))[...,None]
        for j,k0 in enumerate(t):y=leg(y,methods[int(orb[k0])][2],j)
        err=max(err,float(np.max(abs(y.imag))));y=y.real
        residual=alpha*(y-b)
        for j,k0 in enumerate(t):residual-=leg(y,methods[int(orb[k0])][0],j)
        if not triangle:err=max(err,float(np.max(abs(residual))))
        den=math.prod(math.factorial(t.count(a)) for a in set(t))
        weight=24*24/den
        for h in active:
            mat=weight*v[h].reshape(-1,dim).T@y.reshape(-1,dim*len(active))
            for j,k in enumerate(active):
                x=mat[:,dim*j:dim*(j+1)];out[where[h],:,where[k],:]+=x
                if len(active)==4:generic[where[h],:,where[k],:]+=x
    if analyze is not None:
        return analyze(out,RR,gener,charges,labels,alpha,err)
    if triangle:
        from check_first_covariance import expm
        t=2.2*n;t2=.23*n;T0=t-.62*n-t2
        kernels=[sum(out[k,:,h,:]@expm(t2*gener[h])@out[h,:,k,:]
                     for h in range(K) if h!=k) for k in range(K)]
        sample=[]
        for points in (8,16):
            nodes,w=np.polynomial.legendre.leggauss(points);s=(1+nodes)/2;ww=w/2
            raw=corner=left=right=diagonal=0.
            for T0m,ch,J in zip(gener,charges,kernels):
                zr=np.linalg.solve(-T0m,ch);zl=np.linalg.solve(-T0m.T,ch)
                corner+=T0/t*(zl@J@zr)
                for i,wi in zip(s,ww):
                    a=T0*i;A=expm(a*T0m)
                    left-=wi*T0/t*(zl@A@J@zr)
                    right-=wi*T0/t*(zl@J@A@zr)
                    diagonal+=wi*T0/t*(zl@A@J@expm((T0-a)*T0m)@zr)
                    for j,wj in zip(s,ww):
                        b=(T0-a)*j
                        raw+=wi*wj*T0*(T0-a)*(T0-a-b)/t*(ch@A@J@expm(b*T0m)@ch)
            byparts=corner+left+right+diagonal;de=abs(raw-byparts)
            if points==16:assert de<2e-11,(raw,byparts)
            sample.append(dict(order=points,raw=float(raw),by_parts=float(byparts),gap=float(de),
                          terms=[float(x) for x in (corner,left,right,diagonal)]))
        return dict(n=n,M=m,physical_end=t,inner_durations=[.31*n,t2,.31*n],
                    observable='same face-imbalance source on both ends, before 1/n and outer loss sign',samples=sample)
    def split(a):
        vals=np.zeros(4);whole=0.
        for h in range(K):
            left=[ll[k]@a[k,:,h,:] for k in range(K)]
            right=[RR[h]@a[h,:,k,:]@xx[k] for k in range(K)]
            whole+=sum(left)@sum(right)
            for k1,k2 in itertools.product(range(K),repeat=2):
                i=0 if k1==h==k2 else 1 if (k1==h or k2==h) else 2 if k1!=k2 else 3
                vals[i]+=left[k1]@right[k2]
        return vals/alpha**4,abs(whole-sum(vals))/alpha**4
    aa,ea=split(out);gg,eg=split(generic);err=max(err,ea,eg)
    assert err<2e-10,err
    return dict(n=n,M=m,epsilon=eps,alpha_n=rate,number_of_unordered_tuples=tuples,
                channels=['stay_twice','one_change','two_changes_new_wave','two_changes_back'],
                fourth_coefficient_for_two_four_line_intervals=aa.tolist(),
                distinct_waves_inside_both_quartets=gg.tolist(),max_residual=err)
if __name__=='__main__':
    print(json.dumps([board(n,m,r) for n,m,r in [(1,3,1.),(2,3,.5),(2,3,1.5),(2,4,1.)]],indent=2))
