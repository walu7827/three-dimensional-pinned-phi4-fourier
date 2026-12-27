"""R111. Physical-width reductions, and force-weighted angular currents in the original slab."""
import json
import numpy as np
from check_zero_width import gibbs_matrix
from check_short_returns import split
from check_residence_filter import expm
from check_reverse import stiffness,draw


def rotations(N):
    # Axial skew matrices on the interior, odd under normal reflection.
    res=[]
    for i in range(1,N-1):
        for j in range(i+1,N-1):
            if (i,j)>(N-1-j,N-1-i):continue
            a=np.zeros((N,N));a[i,j]=1.;a[j,i]=-1.
            a-=a[::-1,::-1].copy();a/=np.linalg.norm(a);res.append(a)
    return res


def exact(N,order):
    eps=.2;K,_,_,basis,k,gram,raw,op,mat=gibbs_matrix(order,N,eps)
    L=np.linalg.inv(np.linalg.cholesky(gram)); T=L@raw@L.T
    sym=(T+T.T)/2;ham=(T-T.T)/2
    eye=np.eye(len(T));par=np.array([(-1.)**sum(i>=N for i in b[0][1]) for b in basis])
    ids=[i for i,b in enumerate(basis) if all(max(idx)<N for _,idx in b)]
    pos,_=split(np.linalg.solve(L.T,eye[:,ids]));a=rotations(N)
    fields=[]
    for A in a:
        coeff=[]
        for i,j in zip(*np.nonzero(A)):
            coeff.extend([(A[i,j]*K[j,l],(i+N,l)) for l in np.flatnonzero(K[j])])
            coeff.append((eps*A[i,j],(i+N,j,j,j)))
        fields.append(coeff)
    ang,_=split(L@mat(basis,fields))
    bath=(L@mat(basis,[[(.5,(N,N)),(-.5,(2*N-1,2*N-1))]]))[:,0]
    F=np.column_stack([pos,ang]);V=T@F
    assert np.linalg.norm(F.T@V)<1.e-10 and np.linalg.norm(sym@F)<1.e-10
    K0=V@np.linalg.inv(V.T@V);_,R=split(np.column_stack([F,V]))
    c=R.T@ham@K0;e=R.T@sym@K0;d=R.T@T@R;rb=R.T@bath
    assert np.linalg.norm(bath-R@rb)<1.e-10
    co=c[:,pos.shape[1]:];ce=c[:,:pos.shape[1]]
    l,sv,_=np.linalg.svd(co,full_matrices=False)
    threshold=float(np.mean(sv));q=l[:,sv>threshold]*sv[sv>threshold]
    mats=[np.eye(len(d))+c@c.T,np.eye(len(d))+q@q.T,np.eye(len(d))]
    solve=np.linalg.solve
    coup=K0.T@ham@K0
    assert np.linalg.norm(coup+coup.T)<1.e-10
    rows=[]
    for z in (0.,.1,.01,.001,.0001):
        x=solve(T+z*eye,bath);true=float(bath@x)
        hz=np.eye(len(F.T))+z*K0.T@T@K0+z*z*K0.T@K0
        mz=np.eye(len(d))-(c+e)@solve(hz,(-c+e).T)
        yy=solve(d+z*mz,rb)
        vals=[];er=abs(true-float(rb@yy))
        for m in mats:
            y=solve(d+z*m,rb)
            vals.append(float(rb@y))
        y=solve(d+z*mats[1],rb); th=R.T@(par[:,None]*R)
        oddstress=float(np.linalg.norm(q.T@y)**2)
        deriv=float(-rb@solve(d+z*mats[1],mats[1]@y))
        signerr=abs(deriv+float(y@th@y)-oddstress)
        assert er<1.e-11 and signerr<1.e-10 and (z>0 or max(abs(t-true) for t in vals)<1.e-11)
        rows.append(dict(z=z,physical=true,joint_error=er,all_weights=vals[0],large_odd_only=vals[1],
                         unweighted=vals[2],odd_stress=oddstress,signed_derivative_error=signerr))
    # Build an explicitly constrained, incomplete polynomial trial. No DC solution enters it.
    k0=k;na=(len(T)-k0)//5
    hi=np.eye(len(T))[:,k0:k0+na]
    lo=np.eye(len(T))[:,:k0]
    invb=lo@solve(T[:k0,:k0],bath[:k0])
    directions=hi-lo@solve(T[:k0,:k0],T[:k0]@hi)
    fit=T[k0:]@directions;target=(bath-T@invb)[k0:]
    coef=np.linalg.lstsq(np.vstack((fit,.12*np.eye(na))),np.r_[target,np.zeros(na)],rcond=None)[0]
    trial=invb+directions@coef;res=T@trial-bath
    assert np.linalg.norm(res[:k0])<2.e-10
    dc=float(bath@solve(T,bath));ranks=[];walker=[]
    n=N-1;en=expm(-n*T);ave=solve(T,en-en@en)/n
    mix=(eye+(ave+ave.T)/2)/2
    for tau in (-1,1):
        ids=[i for i,b in enumerate(basis) if par[i]==tau and all(N not in ix and 2*N-1 not in ix for _,ix in b)]
        f0,_=split(np.linalg.solve(L.T,eye[:,ids]));pf=f0.T@res
        ww=f0.T@mix@f0;lam,oq=np.linalg.eigh(ww);amp=n*(oq.T@pf)**2
        htot=float(np.sum(amp/(1-lam)));head=float(np.sum(amp*(1-lam**12)/(1-lam)))
        je=(f0.T@solve(T+eye/n,f0))/n;de=np.eye(len(lam))-(je+je.T)/2
        qg=float(n*pf@solve(de,pf))
        low=float(lam.min());high=float(lam.max())
        assert -.000001<=low<=high<1 and 0<=head<=htot+1.e-10
        walker.append(dict(parity=tau,compact_cost=htot,exponential_cost=qg,
                           first_twelve=head,after_twelve=htot-head,max_eigenvalue=high))
        v=f0@(pf/np.linalg.norm(pf));_,sub=split(pf[:,None]);neutral=f0@sub
        for s in (.15,.03,.006):
            def response(F):
                G,_=split(T@F);_,R0=split(np.column_stack([F,G]));br=R0.T@T@R0+s*np.eye(R0.shape[1])
                return R0@solve(br,R0.T@bath),R0,br,G
            prev=None
            for nr in sorted(set([0,neutral.shape[1]//2,neutral.shape[1]])):
                F=neutral[:,:nr];y,R0,br,G=response(F)
                # Use the original, positive-width resolvent to reconstruct the compressed readout.
                xr=solve(T+s*eye,bath);rg=solve(T+s*eye,G)
                gram=G.T@rg
                cond=xr-rg@solve(gram,G.T@xr)
                gramerr=float(np.linalg.norm(cond-y))
                assert gramerr<2.e-9
                if prev is not None:
                    dy=y-prev; en=float(dy@(sym+s*eye)@dy)
                    assert abs(en+tau*(bath@(prev-y)))<2.e-9
                prev=y
            ya,_,_,_=response(np.column_stack([F,v]))
            rv=R0@solve(br,R0.T@v);beta=float(1-s*(v@rv))
            charge=float(s*(v@y)**2/beta)
            tr=float(bath@y);al=float(bath@ya)
            assert beta>0 and abs(-tau*(tr-al)-charge)<3.e-9
            assert abs(beta-np.linalg.norm(v-s*rv)**2-s*(rv@sym@rv))<2.e-9
            # In the finite basis all face-free tests of the selected parity were then exhausted.
            assert (al<=dc+s*.5+1.e-9 if tau==-1 else al>=dc-s*.5-1.e-9)
            # Check with the original transfer on the final unprotected space as well.
            # Original exponential-wait displacement. Test its one-direction minimum and the residual-only cost.
            rr0=solve(T+s*eye,f0)
            J=s*f0.T@rr0;J=(J+J.T)/2
            disp=np.eye(len(pf))-J
            dual=float(pf@solve(disp,pf)/s);heatvec=f0.T@solve(T+s*eye,bath)
            heat=float(s*heatvec@solve(disp,heatvec))
            varmin=1/float((pf/np.linalg.norm(pf))@solve(disp,pf/np.linalg.norm(pf)))
            first=float(pf@(np.eye(len(pf))+J+J@J)@pf/s)
            assert abs(heat+tau*(float(bath@solve(T+s*eye,bath))-al))<3.e-9
            assert abs(dual-np.linalg.norm(pf)**2/(s*varmin))<1.e-9 and first<=dual+1.e-10
            assert abs(np.sqrt(heat)-np.sqrt(dual))<=np.sqrt(s)*np.linalg.norm(trial)+np.linalg.norm(res)/np.sqrt(s)+1.e-9
            ranks.append(dict(z=s,parity=tau,residual_dual_cost=dual,heat_cost=heat,min_displacement=varmin,
                              first_three_residual_terms=first,neutral_rank=F.shape[1],remaining_residual_norm=float(np.linalg.norm(pf)),
                              positive_defect=beta,charge=charge,protected=tr,full=al,gram_error=gramerr,
                              constrained_trial_error=float(np.linalg.norm(R0.T@T@R0@(R0.T@trial)-R0.T@(bath+res)))))
    return dict(N=N,M=1,order=order,epsilon=eps,position=len(ids),rotation=len(a),
                odd_singular_values=sv.tolist(),odd_threshold=threshold,
                position_stress_norm=float(np.linalg.norm(ce,2)),cross_term_norm=float(np.linalg.norm(coup,2)),
                face_term_norm=float(np.linalg.norm(e,2)),rows=rows,parity_comparisons=ranks,
                full_dc=dc,crossing_walk=walker,trial_residual=float(np.linalg.norm(res)),trial_norm=float(np.linalg.norm(trial)))


def physical(n,m,seed,count=2048):
    N=n+1;D=m*m;kt=stiffness(n,m);eps=n**-.5
    ax=1.+np.arange(n-1);modes=np.sin(np.outer(np.arange(1,n),ax)*np.pi/n)*np.sqrt(2/n)
    col=lambda j:np.r_[0.,modes[:,j-1],0.]
    near=(1,2);far=(1,2*((n-1)//2))
    pairs=[near,far];rng=np.random.default_rng(seed);chol=np.linalg.cholesky(np.linalg.inv(kt))
    mats=[]
    for j,l in pairs:
        i,k=col(j),col(l);A=np.kron(np.outer(i,k)-np.outer(k,i),np.eye(D))/np.sqrt(2*D)
        mats.append(A)
    vals=[[],[]]
    for it in range(count//64):
        q,p,*_=draw(rng,64,chol,eps);q=q[::2];p=p[::2]
        force=q@kt+eps*q**3
        hessp=p@kt+3*eps*q*q*p
        for i,A in enumerate(mats):
            h=force@A.T
            f=(h*p).sum(axis=1);t=-(p*(hessp@A.T)).sum(axis=1)
            linear=-(p*((p@kt)@A.T)).sum(axis=1)
            # Independent generator derivative of p.A grad U along (p,-grad U).
            step=2.e-6
            def field(x,v):return (v*((x@kt+eps*x**3)@A.T)).sum(axis=1)
            fd=(field(q+step*p,p-step*force)-field(q-step*p,p+step*force))/(2*step)
            assert np.max(abs(fd+t))<4.e-8
            ss=(A@kt-kt@A)/2
            # Momentum can be integrated exactly for each independent Gibbs position.
            S=ss[None]+1.5*eps*A[None]*(q[:,None,:]**2-q[:,:,None]**2)
            cond=2*np.einsum('bij,bij->b',S,S)
            vals[i].append(np.stack([f*f,t*t,cond,(t-linear)**2],axis=1))
    out=[]
    for tag,pair,A,sam in zip(('near','far'),pairs,mats,vals):
        a=np.concatenate(sam);v=a.mean(axis=0);se=a.std(axis=0,ddof=1)/np.sqrt(count)
        out.append(dict(kind=tag,pair=list(pair),commutator_norm=float(np.linalg.norm(A@kt-kt@A)),
                        second_moments=v.tolist(),standard_errors=se.tolist(),
                        conditional_rate=float(np.sqrt(v[2]/v[0]))))
    return dict(n=n,M=m,epsilon=eps,seed=seed,independent_states=count,
              moment_order=['current','true_derivative','momentum_integrated_derivative','nonlinear_correction'],
              rows=out)


if __name__=='__main__':
    print(json.dumps(dict(galerkin=[exact(N,o) for N in (4,5) for o in (96,128)],
                          microscopic=[physical(n,3,11100+n) for n in (5,8,12)]),indent=2))
