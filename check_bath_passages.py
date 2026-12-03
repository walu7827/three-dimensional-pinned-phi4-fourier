"""R97. Static true-slab witnesses and independent finite graded Schur checks."""
import json
from itertools import combinations_with_replacement
from math import prod, factorial, sqrt
import numpy as np
from grade_hermite import assemble
from check_reverse import draw, stiffness


def graded(layers, top, order, eps=.2):
    n = layers-1
    jrange = range(2,top+1,2)
    mirror = lambda t: tuple(sorted(a//layers*layers+layers-1-a%layers for a in t))
    basis = [[(1.,t),(-1.,mirror(t))] for j in jrange
             for t in combinations_with_replacement(range(2*layers),j) if t<mirror(t)]
    gr = np.array([len(f[0][1]) for f in basis])
    nf = np.array([sum(x in (layers,2*layers-1) for x in f[0][1]) for f in basis])
    th = np.array([(-1)**sum(x>=layers for x in f[0][1]) for f in basis])
    q = nf>0
    pin = np.eye(layers)+np.diff(np.eye(layers),axis=0).T@np.diff(np.eye(layers),axis=0)
    kh = pin.copy()
    for _ in range(100):
        kh = pin+3*eps*np.diag(np.diag(np.linalg.inv(kh)))
    T,b,_,chol = assemble(layers,top,order,eps,pin,basis,int((gr==2).sum()),with_factor=True)
    K,B=n*T,np.sqrt(n)*b
    err=[np.max(abs((T+T.T)/2-np.diag(nf)))]
    cut=top-2
    active=q & (gr<=cut)
    rem=~active
    tc=.9
    powers=28
    modified=K.copy()
    for j in jrange:
        if j>cut:
            continue
        jj=np.flatnonzero(gr==j)
        z=jj[q[jj]]
        hi=(gr==j+2)&q
        err.append(np.max(abs(K[np.ix_(hi,(gr==j)&~q)])))
        modified[np.ix_(z,hi)]=0
        modified[np.ix_(hi,z)]=0
        idx={basis[i][0][1]:v for v,i in enumerate(jj)}
        raw=np.zeros((len(jj),len(jj)))
        for col,ind in enumerate(jj):
            for sign,t in basis[ind]:
                for v,a in enumerate(t):
                    rest=t[:v]+t[v+1:]
                    if a<layers:
                        terms=[(a+layers,-1.)]
                    else:
                        terms=list(enumerate(kh[a-layers]))
                        if a in (layers,2*layers-1):
                            terms.append((a,1.))
                    for where,coef in terms:
                        dst=tuple(sorted(rest+(where,)))
                        if dst in idx:
                            raw[idx[dst],col]+=sign*coef
        lead=[.65**sum(x<layers for x in t)*sqrt(prod(factorial(t.count(a)) for a in set(t)))
              for i in jj for t in [basis[i][0][1]]]
        o=chol[np.ix_(jj,jj)].T@np.diag(lead)
        hj=(o@raw@np.linalg.inv(o))[np.ix_(q[jj],q[jj])]
        pol=np.eye(len(z))*tc
        term=pol.copy()
        for k in range(1,powers+1):
            term=term@(-tc*hj)/(k+1)
            pol+=term
        modified[np.ix_(z,z)]=n*np.linalg.inv(pol)
    rows = []
    for s in (.00001,.25):
        baseline=K+s*np.eye(len(B))
        mat=modified+s*np.diag(rem.astype(float))
        E=mat-baseline
        err.append(np.linalg.norm(E[~q,:])+np.linalg.norm(E[:,~q]))
        a=mat[np.ix_(rem,rem)]
        h=mat[np.ix_(active,active)]
        g=mat[np.ix_(active,rem)]
        err.append(np.linalg.norm(g+mat[np.ix_(rem,active)].T))
        eff=a+g.T@np.linalg.solve(h,g)
        rowgr=gr[rem]
        err.append(np.max(abs(eff[np.abs(rowgr[:,None]-rowgr[None,:])>2])))
        v=np.linalg.solve(K+.12*np.eye(len(B)),B)
        # Enforce the low equations before forming the two edge forces.
        low=gr<=cut
        v+=np.linalg.lstsq(K[low,:],B[low]-K[low,:]@v,rcond=None)[0]
        z=[B-K@(v*(gr<=k)) for k in (2,cut)]
        for force,kk in zip(z,(2,cut)):
            err.append(np.linalg.norm(force[~np.isin(gr,[kk,kk+2])]))
        src,dst=(th*z[0])*(~q),z[1]*(~q)
        full=src@np.linalg.solve(mat,dst)
        small=src[rem]@np.linalg.solve(eff,dst[rem])
        err.append(abs(full-small))
        hb=np.linalg.solve(h,B[active])
        dual=g.T@np.linalg.solve(h.T,B[active])
        assert np.linalg.norm(B[rem])<1e-12
        direct=B[active]@hb
        correction=dual@np.linalg.solve(eff,g.T@hb)
        err.append(abs(B@np.linalg.solve(mat,B)-(direct-correction)))
        u=np.linalg.solve(baseline,z[1])
        adj=np.linalg.solve(mat.T,th*z[0])
        exact=(th*z[0])@u
        change=(th*z[0])@np.linalg.solve(mat,z[1])-exact
        err.append(abs(change+adj@E@u))
        # A general deterministic probe prevents vanishing signals hiding a sign error.
        rng=np.random.default_rng(9719)
        x,y=rng.normal(size=(2,rem.sum()))
        wrong=x@np.linalg.solve(a,y)
        rr=np.zeros(len(B));rr[rem]=y
        probe=x@np.linalg.solve(mat,rr)[rem]
        err.append(abs(probe-x@np.linalg.solve(eff,y))/(1+abs(probe)))
        rows.append(dict(s=s,original_cross=exact,modified_cross=full,
                         schur_cross=small,naive_probe_error=abs(probe-wrong),
                         normalized_perturbation=np.linalg.norm(E[np.ix_(q,q)]/
                         np.sqrt(n*nf[q,None]*n*nf[None,q]),2)))
    assert max(err)<2e-9 and min(r['naive_probe_error'] for r in rows)>1e-5
    return dict(layers=layers,top=top,order=order,states=len(B),
                cutoff=cut,time_cut=tc,terms=powers+1,max_error=max(err),rows=rows)


def static(n,m,seed,count=4096,batch=128):
    rng=np.random.default_rng(seed)
    k=stiffness(n,m); chol=np.linalg.cholesky(np.linalg.inv(k)); eps=n**-.5
    samples=[]; tries=0
    for _ in range(count//batch):
        q,_,_,attempts=draw(rng,batch,chol,eps)
        q=q[::2]; tries+=attempts
        g=q@k+eps*q**3
        psi=g**3-3*g*(np.diag(k)+3*eps*q*q)+6*eps*q
        raw=(q**3*psi).reshape(batch,n+1,m*m).mean(axis=2)
        samples.append(np.stack(((raw[:,0]+raw[:,-1])/2,(raw[:,1]+raw[:,-2])/2),axis=1))
    data=np.concatenate(samples)
    return dict(n=n,M=m,seed=seed,count=count,proposals=tries,epsilon=eps,prediction=6.,
                estimates=data.mean(axis=0).tolist(),independent_se=(data.std(axis=0,ddof=1)/np.sqrt(count)).tolist())


def handoff(n):
    # At fixed transverse site, degree-two monomials; include transverse neighbors.
    m=3; k=stiffness(n,m); N=len(k); left,right=0,n*m*m
    def step(vals):
        out={}
        for t,v in vals.items():
            for j,a in enumerate(t):
                terms=[(N+a,-1.)] if a<N else list(enumerate(k[a-N]))
                if a>=N and (a-N<m*m or a-N>=n*m*m):
                    terms.append((a,1.))
                for b,c in terms:
                    dst=tuple(sorted((b,t[1-j])))
                    if c and any(x>=N and ((x-N)<m*m or x-N>=n*m*m) for x in dst):
                        out[dst]=out.get(dst,0.)+c*v
        return out
    target=(left,N+right)
    with_far=step(step({(N+left,right):1.})).get(target,0.)
    no_far=step(step({(N+left,m*m):1.})).get(target,0.)
    assert with_far==-k[left,left] and no_far==0
    return dict(n=n,M=m,opposite_face_spectator=with_far,interior_spectator=no_far)


def surface_mean(m):
    k=2*np.pi*np.arange(m)/m
    a=7-2*np.cos(k[:,None])-2*np.cos(k[None,:])
    r=2/(a+1+np.sqrt((a+1)**2-4))
    return float(np.mean(.5/(a-r)))


def direct_surface(n, angles):
    # Independent ordered-tensor calculation with symmetric unit source e x e.
    layers=n+1; d=2*layers
    pin=(5-2*np.cos(angles).sum())*np.eye(layers)
    delta=np.diff(np.eye(layers),axis=0)
    kh=pin+delta.T@delta
    lam,v=np.linalg.eigh(kh)
    root=(v*np.sqrt(lam))@v.T
    zero=np.zeros_like(kh)
    J=np.block([[zero,root],[-root,zero]])
    def solve(faces,signs,adj=False,return_all=False):
        active=np.zeros(d,dtype=bool); active[faces]=True
        mat=(-J if adj else J)+np.diag(active.astype(float))
        take=np.argwhere(active[:,None]|active[None,:])
        i,j=take.T
        restricted=mat[i[:,None],i[None,:]]*(j[:,None]==j[None,:])
        restricted+=mat[j[:,None],j[None,:]]*(i[:,None]==i[None,:])
        b=sum(w*((i==f)&(j==f)) for f,w in zip(faces,signs))
        x=np.linalg.solve(restricted,b)
        if return_all:
            out=np.zeros((d,d));out[i,j]=x
            return out
        return float(b@x)
    l,r=layers,2*layers-1
    both=solve([l,r],[1/np.sqrt(2),-1/np.sqrt(2)])
    left=solve([l],[1.])
    finite=.5*np.linalg.inv(np.eye(layers)+kh)[0,0]
    a=float(kh[0,0]+1)
    root_r=2/(a+1+np.sqrt((a+1)**2-4))
    half=.5/(a-root_r)
    column_error=two_column_error=0.
    trunc_rows=[]
    for adj in (False,True):
        two=solve([l,r],[1/sqrt(2),-1/sqrt(2)],adj,True)
        reconstructed=np.zeros_like(two)
        for f,sign in ((l,1.),(r,-1.)):
            ind=f-layers
            eye=np.eye(layers)
            W=np.linalg.inv(eye+kh)
            p=np.eye(d)[f]
            def column(w):
                # A physical q coefficient is multiplied by K^{-1/2} in energy coordinates.
                q=np.linalg.solve(root,w-eye[:,ind])*(-1. if adj else 1.)
                v=np.r_[q,w]-w[ind]*p
                return (w[ind]*np.outer(p,p)+np.outer(p,v)+np.outer(v,p))/2
            exact=solve([f],[1.],adj,True)
            guess=column(W[:,ind])
            column_error=max(column_error,float(np.linalg.norm(guess-exact)))
            reconstructed+=sign*guess/sqrt(2)
            for b in (1,4,16):
                R=eye-(eye+kh)/14.
                w=sum(np.linalg.matrix_power(R,i)[:,ind] for i in range(b+1))/14.
                assert np.all(w[abs(np.arange(layers)-ind)>b]==0)
                trunc_rows.append(float(np.linalg.norm(column(w)-exact)/(6/7)**(b+1)))
        two_column_error=max(two_column_error,float(np.linalg.norm(reconstructed-two)))
    assert (abs(left-finite)<2e-13 and abs(both-half)<.01
            and column_error<2e-13 and max(trunc_rows)<2.)
    return dict(n=n,k=list(angles),two_faces=both,single_face=left,
                finite_formula=float(finite),half_space=half,
                two_vs_single=abs(both-left),column_error=column_error,
                two_column_error=two_column_error,max_scaled_truncation=max(trunc_rows))


def local_force(n,m,b,seed):
    # Conditional Gaussian integration on the physical two-face momentum variables.
    rng=np.random.default_rng(seed)
    kh=stiffness(n,m); dim=len(kh); I=np.eye(dim)
    R=I-(I+kh)/14
    W=sum(np.linalg.matrix_power(R,i) for i in range(b+1))/14
    D=I-W
    sign=np.r_[np.ones(m*m),np.zeros(dim-2*m*m),-np.ones(m*m)]
    face=np.flatnonzero(sign); gamma=abs(sign)
    S=np.diag(sign)
    LL=np.diag(sign>0); RR=np.diag(sign<0)
    A=(S@W+W@S-LL@W@LL+RR@W@RR)/2
    q=rng.normal(size=dim); p=rng.normal(size=dim)*(1-gamma)
    force=kh@q+n**-.5*q**3
    # This cubature integrates every conditional polynomial of degree <= 2 exactly.
    pgrid=np.stack([p+s*sqrt(len(face))*I[f] for f in face for s in (-1.,1.)])
    errors=[]
    for orientation in (-1.,1.):
        C=orientation*S@D
        gradp=2*pgrid@A.T+q@C.T
        gradq=pgrid@C
        generator=(pgrid*gradq).sum(axis=1)-((force+gamma*pgrid)*gradp).sum(axis=1)
        generator+=2*gamma@np.diag(A)
        explicit=sign@(orientation*np.diag(D)-force*(W@p+orientation*D@q))
        errors.append(float(abs(generator.mean()-explicit)*sqrt(n)/(2*m)))
    assert max(errors)<1e-12
    return dict(n=n,M=m,b=b,seed=seed,plus_error=errors[0],minus_error=errors[1])


if __name__=='__main__':
    print(json.dumps(dict(graded=[graded(N,d,o) for N,d in ((2,8),(3,6))
                                   for o in (96,128)],
                          static=[static(3,3,9703),static(5,4,9705)],
                          handoff=[handoff(7),handoff(10)],
                          surfaces=[direct_surface(n,k) for k in ((0.,0.),(.7,1.1))
                                    for n in (4,8,12)],
                          half_space_mean=[surface_mean(m) for m in (64,128)],
                          local_forces=[local_force(4,3,1,9721),local_force(6,4,3,9727)]),indent=2))
