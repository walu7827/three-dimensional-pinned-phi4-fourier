"""R101: complete first insertion and chronological transport in the original slab."""
import json
import numpy as np
from check_reverse import draw, stiffness
from check_late_heat_scales import PHI


def harmonic(n,m,eps):
    # All transverse modes of the 3D slab, including the two free faces.
    z=np.unique(np.round((4*np.sin(np.pi*np.arange(m)/m)**2)[:,None]+
                         4*np.sin(np.pi*np.arange(m)/m)**2,12),return_counts=True)
    N=n+1; I=np.eye(N); bare=I+np.diff(I,axis=0).T@np.diff(I,axis=0)
    wt=z[1]/m**2; c=np.ones(N)*.2
    for _ in range(100):
        mats=bare+z[0][:,None,None]*I+np.diag(3*eps*c)
        new=np.einsum('a,aii->i',wt,np.linalg.inv(mats))
        if np.max(abs(c-new))<2e-15:break
        c=(new+c)/2
    assert np.max(abs(c-new))<1e-13
    G=np.diag(np.r_[1.,np.zeros(n-1),1.]); modes=[]
    for K in mats:
        A=np.block([[0*I,I],[-K,-G]])
        C=np.zeros_like(A); C[:N,:N]=np.linalg.inv(K);C[N:,N:]=I
        e,V=np.linalg.eig(A); inv=np.linalg.inv(V)
        assert e.real.max()<0
        F=I[:,[0,-1]]
        U=np.vstack((0*F,F))
        # Analytic first moment from two independent positive Gramians.
        def gram(T,F):
            Z=np.linalg.inv(T); y=Z@F
            return (T@(-(y@y.conj().T)/(e[:,None]+e.conj()))@T.conj().T).real
        left=gram(V,U[:,:1]); rightobs=gram(inv.T,U[:,1:])
        modes.append((A,C,e,V,inv,2*np.trace(left@rightobs)))
    moment=float(wt@np.array([v[-1] for v in modes]))
    assert 0<moment<n+1
    def legs(t):
        sh=np.asarray(t).shape; arr=np.asarray(t).reshape(-1)
        kernels=np.zeros((len(arr),N,2))
        for w,(_,C,e,V,inv,_) in zip(wt,modes):
            exp=np.exp(arr[:,None]*e)
            for j,col in enumerate((N,2*N-1)):
                kernels[:,:,j]+=w*((exp*inv[:,col])@V[:N].T).real**2
        return kernels.reshape(sh+(N,2))
    nodes,weights=np.polynomial.legendre.leggauss(52);x=(1+nodes)/2;wx=weights/2
    def triangle(t):
        one=legs(t*x);two=legs((1-x[:,None])*t*x)
        def bil(l,r):
            return t*np.einsum('u,v,ui,uvi,u->',wx,wx,l,r,1-x)
        return np.array([6*bil(one[:,:,0],two[:,:,:,1]),
                         1.5*bil(one[:,:,0]-one[:,:,1],two[:,:,:,0]-two[:,:,:,1])])
    AA=np.stack([v[0] for v in modes]);Cs=np.stack([v[1] for v in modes])
    targets=np.array([.7,1.5,3.])*n
    def evolve(gamma):
        # Direct integration of the covariance temperature derivative and its
        # force derivative, without using time reversal or the convolution.
        V=0*AA; M=0*AA
        noise=0*AA; noise[:,N,N]=2*gamma[0];noise[:,-1,-1]=2*gamma[1]
        J=0.; prev=0.; out=[]
        def deriv(V,M):
            d=3*np.einsum('a,aii->i',wt,V[:,:N,:N])
            b=0*AA;b[:,N:,:N]=-d[None,:,None]*Cs[:,:N,:N]
            av=AA@V;am=AA@M
            read=M[:,-1,-1] if gamma[1]==0 else (M[:,N,N]-M[:,-1,-1])/2
            return (av+av.transpose(0,2,1)+noise,
                    am+am.transpose(0,2,1)+b+b.transpose(0,2,1),wt@read)
        for end in targets:
            steps=int(np.ceil((end-prev)*145));h=(end-prev)/steps;prev=end
            for _ in range(steps):
                a,b,j=deriv(V,M);a2,b2,j2=deriv(V+h*a/2,M+h*b/2)
                a3,b3,j3=deriv(V+h*a2/2,M+h*b2/2)
                a4,b4,j4=deriv(V+h*a3,M+h*b3)
                V+=h*(a+2*a2+2*a3+a4)/6;M+=h*(b+2*b2+2*b3+b4)/6
                J+=h*(j+2*j2+2*j3+j4)/6
            out.append(J/end)
        return out
    ref=np.array([evolve((1.,0.)),evolve((.5,-.5))]).T
    exact=np.array([triangle(t) for t in targets])
    err=float(np.max(abs(exact-ref)))
    assert err<2e-8 and (exact[:,0]>=0).all()
    assert np.max(abs(exact)*targets[:,None])<=3*np.sum(c*c)/8+1e-12
    return dict(n=n,M=m,epsilon=eps,physical_times=targets.tolist(),
                first_insertions=exact.tolist(),columns=['left_to_right','Hartree_minus_net'],
                independent_covariance_ode_max_error=err,harmonic_cross_first_time_moment=moment,
                moment_upper_bound=n+1)


def graph(n,m):
    idx=np.arange((n+1)*m*m).reshape(n+1,m,m)
    edges=np.vstack([np.stack((a.ravel(),b.ravel()),axis=1) for a,b in
                     ((idx[:-1],idx[1:]),(idx,np.roll(idx,-1,axis=1)),
                      (idx,np.roll(idx,-1,axis=2)))])
    return edges.T


def trace_packets(curr,left,right):
    # curr has per-step directed cell transfers; ports are external nodes.
    # The minimum stock is found from the entire measured window.
    # Each substep sends at most the stock already available at its beginning.
    count=len(curr[0]);nc=int(max(np.max(left),np.max(right))-1)
    L,R=nc,nc+1
    inc=np.zeros((len(left),nc+2))
    inc[np.arange(len(left)),left]-=1;inc[np.arange(len(left)),right]+=1
    balance=curr@inc
    delta=np.concatenate((np.zeros((1,count,nc)),np.cumsum(balance[:,:,:nc],axis=0)))
    stocks=1+delta-delta.min(axis=0); col=np.zeros((count,nc,3))
    col[:,:,0]=stocks[0];out=np.zeros((count,2,3)); ceiling=0.;err=0.
    ports=-balance[:,:,nc:].sum(axis=0)
    # The graph is small. Sum per edge with matrix incidence, retaining direction.
    for k,flow in enumerate(curr):
        f=np.concatenate((np.maximum(flow,0),np.maximum(-flow,0)),axis=1)
        src=np.r_[left,right];dst=np.r_[right,left]
        take=np.eye(nc+2)[src]; give=np.eye(nc+2)[dst]
        deb=f@take[:,:nc]
        parts=max(1,int(np.ceil(max(np.max(deb),np.max(f@give[:,:nc]))*1.01)))
        ceiling=max(ceiling,float(np.max(deb)))
        for i in range(parts):
            stock=stocks[k]+(i/parts)*balance[k,:,:nc]
            fr=np.concatenate((col/stock[:,:,None],np.broadcast_to(
                np.eye(3)[1:][None],(count,2,3))),axis=1)
            packet=(f/parts)[:,:,None]*fr[:,src,:]
            all_in=np.einsum('bej,ei->bij',packet,give,optimize=True)
            all_out=np.einsum('bej,ei->bij',packet,take,optimize=True)
            col+=all_in[:,:nc]-all_out[:,:nc];out+=all_in[:,nc:]
        err=max(err,float(np.max(abs(col.sum(axis=2)-stocks[k+1]))),
                max(0.,float(-col.min())))
    through=out[:,1,1]-out[:,0,2]
    ledger=np.column_stack((through+col[:,:,1].sum(axis=1)-out[:,0,0],
                            -through+col[:,:,2].sum(axis=1)-out[:,1,0]))
    err=max(err,float(np.max(abs(ledger-ports))))
    assert err<1e-9
    return through,out[:,1,1],out[:,0,2],err


def micro(n,m,seed,count=192,batch=16,d=1.5,dtc=.12):
    """Energy-conserving discrete-gradient Hamiltonian steps, plus exact bath OU."""
    K=stiffness(n,m);eps=n**-.5;D=m*m;N=len(K);rng=np.random.default_rng(seed)
    chol=np.linalg.cholesky(np.linalg.inv(K));i,j=graph(n,m)
    assert count%batch==0
    cell=np.arange(N)-D;nc=N-2*D
    cell[:D]=nc;cell[-D:]=nc+1
    keep=cell[i]!=cell[j];a,b=cell[i[keep]],cell[j[keep]]
    scale=m*np.sqrt(n); stats=[];err=0.;rev_err=0.; ledger=0.; trials=0
    def H(x,p):
        vals=p*p/2+x*x/2+eps*x**4/4
        for l,r in ((i,j),(j,i)):
            for s in range(len(vals)):np.add.at(vals[s],l,(x[s,l]-x[s,r])**2/4)
        return vals
    def step(state,h,noise,save):
        nonlocal err
        x,p,Q,_=state
        def ham(k):
            nonlocal err
            y=x+k*p
            for _ in range(24):
                force=(x+y)@K/2+eps*(x+y)*(x*x+y*y)/4
                v=p-k*force/2;up=x+k*v
                gap=np.max(abs(up-y));y=up
                if gap<2e-14:break
            else:raise ArithmeticError(gap)
            vf=p-k*force/2; pf=2*vf-p
            flow=k*(vf[:,i]+vf[:,j])*(x[:,i]+y[:,i]-x[:,j]-y[:,j])/4
            if save is not None:save.append(flow[:,keep])
            if not state[3]:
                diff=H(y,pf)-H(x,p)
                for s in range(len(x)):
                    np.add.at(diff[s],i,flow[s]);np.add.at(diff[s],j,-flow[s])
                err=max(err,float(np.max(abs(diff))));state[3]=True
            x[:]=y;p[:]=pf
        ham(h/2)
        faces=np.c_[p[:,:D],p[:,-D:]]
        aft=np.exp(-h)*faces+np.sqrt(-np.expm1(-2*h))*noise
        Q+=((aft-faces)*(aft+faces)/2).reshape(len(p),2,D).sum(axis=2)/scale
        p[:,:D],p[:,-D:]=aft[:,:D],aft[:,D:]
        ham(h/2)
    for ib in range(count//batch):
        x,p,_,tries=draw(rng,batch,chol,eps);trials+=tries
        fine=[x[::2].copy(),p[::2].copy(),np.zeros((batch,2)),False]
        coarse=[v.copy() if isinstance(v,np.ndarray) else v for v in fine]
        obs=[[],[]]
        for window,length in enumerate((PHI*d,d,PHI*d)):
            steps=int(np.ceil(n*length/dtc));h=n*length/(2*steps)
            period=(window!=1)
            streams=[[] if period else None,[] if period else None]
            start=[state[2].copy() for state in (fine,coarse)]
            for _ in range(steps):
                g1,g2=rng.normal(size=(2,batch,2*D));g=np.exp(-h)
                step(fine,h,g1,streams[0]);step(fine,h,g2,streams[0])
                step(coarse,2*h,(g*g1+g2)/np.sqrt(1+g*g),streams[1])
            if not period:continue
            for k,st in enumerate((fine,coarse)):
                arr=np.array(streams[k]);Z,lr,rl,le=trace_packets(arr,a,b)
                ledger=max(ledger,le)
                if ib==0 and k==0 and window==0:
                    rr=trace_packets(-arr[::-1],a,b)
                    rev_err=max(float(np.max(abs(rr[0]+Z))),float(np.max(abs(rr[1]-rl))))
                obs[k].append((st[2]-start[k],Z/scale,lr/scale,rl/scale))
        def measure(z):
            (Q,A,lr,rl),(S,B,ll,rr)=z
            bath=-(Q[:,0]*S[:,1]+Q[:,1]*S[:,0])/(2*d)
            prod=A*B/d
            same=np.maximum(prod,0);opp=np.maximum(-prod,0)
            return np.column_stack((bath,prod,prod-bath,same,opp,lr,rl))
        f=measure(obs[0]);c=measure(obs[1]);stats.append(np.stack((f,c-f),axis=-1))
    x=np.concatenate(stats)
    assert err<2e-10 and rev_err<1e-9
    return dict(n=n,M=m,epsilon=eps,seed=seed,count=count,proposals=trials,delay=d,
            duration=PHI*d,max_dt_fine=dtc/2,max_dt_coarse=dtc,
            local_balance_error=err,packet_ledger_error=ledger,reverse_error=rev_err,
            rows=['delayed_bath','through_product','through_minus_bath','same_sign','opposite_sign',
                  'early_left_to_right','early_right_to_left'],columns=['fine','coarse_minus_fine'],
            mean=x.mean(axis=0).tolist(),se=(x.std(axis=0,ddof=1)/np.sqrt(len(x))).tolist())


if __name__=='__main__':
    print(json.dumps(dict(harmonic=[harmonic(3,3,.3),harmonic(5,4,.25)],
                          original=[micro(3,3,10103),micro(5,4,10105)]),indent=2))
