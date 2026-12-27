"""R112. Pointwise residual of a fitted polynomial on original 3D slabs. Not the growing R99 minimizer."""
import json
import numpy as np
from check_reverse import draw,stiffness
from check_quadratic_visits import Basis


def run(n,m,seed,chains=384,updates=12):
    N=n+1;D=m*m;V=N*D;eps=n**-.5;K=stiffness(n,m);rng=np.random.default_rng(seed)
    chol=np.linalg.cholesky(np.linalg.inv(K));index=np.repeat(np.arange(N),D)
    face=(index==0)|(index==n);fi=np.flatnonzero(face);sg=np.sign(n/2-index)
    weights=[sg*face/m,sg*(~face)/m];quad=Basis(n,m)
    M=[1.,0.,1.,0.,3.,0.];power=[(g,a,4-a) for g in range(2) for a in range(5)]
    def mon(q,p,F,a,b,force_average=False):
        def pk(k):
            if force_average:
                v=p**k;v[:,face]=M[k];return v
            return p**k
        return ((-a*q**max(a-1,0)*pk(b+1) if a else 0)
                +(b*q**a*pk(b-1)*F if b else 0)
                +(0 if force_average else face*q**a*(b*p**b-b*(b-1)*p**max(b-2,0))))
    def features(q,p):
        force=q@K+eps*q**3;pf=p*face
        x=quad(q,p);t=(quad(q-p,p+force+pf)-quad(q+p,p-force-pf))/2
        f4=np.column_stack([(q**a*p**b)@weights[g] for g,a,b in power])
        t4=np.column_stack([mon(q,p,force,a,b)@weights[g] for g,a,b in power])
        return np.c_[x,f4],np.c_[t,t4],.5*(p*p-1)@weights[0]
    # Deterministic normalizations and all coordinates are re-used at holdout and on trajectories.
    G=Y=B=0
    for _ in range(4096//64):
        q,p,*_=draw(rng,64,chol,eps);f,t,b=features(q[::2],p[::2])
        G=G+f.T@f;Y=Y+t.T@t;B=B+t.T@b
    co=np.linalg.solve(Y+.025**2*G,B);lo=co[:-len(power)];hi=co[-len(power):]
    eye=np.eye(2*V);d=quad(eye[:,:V],eye[:,V:])@lo
    C=np.diag(d)
    for i in range(2*V-1):
        v=eye[i]+eye[i+1:];v=(quad(v[:,:V],v[:,V:])@lo-d[i]-d[i+1:])/2
        C[i,i+1:]=v;C[i+1:,i]=v
    assert abs(np.trace(C[V:,V:][np.ix_(face,face)]))+abs(C[fi,V+fi].sum())<2.e-10
    fit=[]
    for _ in range(1024//64):
        q,p,*_=draw(rng,64,chol,eps);q=q[::2];p=p[::2];f,t,b=features(q,p)
        assert np.max(abs(np.sum((np.c_[q,p]@C)*np.c_[q,p],axis=1)-f[:,:len(lo)]@lo))<1.e-9
        fit.append(np.c_[f@co,t@co-b,b])
    fit=np.concatenate(fit)
    def obs(q,p):
        force=q@K+eps*q**3;v=p.copy();v[:,face]=0
        # P0 of the generator, from the exact face Gaussian moments of this polynomial.
        Xq=q@C[:V];Xp=v@C[V:];pE=np.sum(-2*v*Xp[:,:V]+2*force*Xq[:,V:],axis=1)
        pO=np.sum(-2*v*Xq[:,:V]+2*force*Xp[:,V:],axis=1)
        for coeff,(g,a,b) in zip(hi,power):
            term=coeff*(mon(q,v,force,a,b,True)@weights[g])
            if (b+1)%2:pO+=term
            else:pE+=term
        return np.sqrt(n)*np.column_stack([pE,pO])
    # Independent conditional quadrature on retained states, evaluated through the original
    # pointwise generator. Each face monomial is univariate of degree <=5 or bilinear.
    # Distinct nonconstant Walsh columns integrate the mixed quadratic terms exactly.
    size=1<<len(fi).bit_length()
    signs=np.array(
        [[(-1.)**((i & k).bit_count()) for k in range(1,1+len(fi))] for i in range(size)])
    def directly(q,p):
        q=np.repeat(q[None,:],size+1,axis=0);p=np.repeat(p[None,:],size+1,axis=0)
        p[0,fi]=0.;p[1:,fi]=np.sqrt(3)*signs
        _,t,b=features(q,p);x=t@co-b
        return np.sqrt(n)*(2*x[0]+x[1:].mean())/3
    qa,pa=q[:4],p[:4];plus=np.array([directly(x,y) for x,y in zip(qa,pa)])
    minus=np.array([directly(x,-y) for x,y in zip(qa,pa)])
    quadrature=float(np.max(abs(obs(qa,pa)-np.c_[(plus+minus)/2,(plus-minus)/2])))
    assert quadrature<1.e-10,quadrature
    def step(q,p,h,z):
        p=p-h/2*(q@K+eps*q**3);q=q+h/2*p
        p[:,face]=np.exp(-h)*p[:,face]+np.sqrt(-np.expm1(-2*h))*z
        q=q+h/2*p;p=p-h/2*(q@K+eps*q**3);return q,p
    allrows=[[[],[]],[[],[]]]
    for _ in range(chains//48):
        qi,vi,*_=draw(rng,48,chol,eps);qi=qi[::2];vi=vi[::2]
        states=[[(qi.copy(),vi.copy()),(qi.copy(),vi.copy())] for _ in range(2)]
        hs=[[[obs(qi,vi)],[obs(qi,vi)]] for _ in range(2)]
        for j in range(updates):
            h=(rng.uniform(n,2*n,(48,1))*(rng.random((48,1))<.5))/48
            signs=[np.ones((48,1)),rng.choice([-1.,1.],(48,1))]
            baths=rng.normal(size=(48,len(fi)))
            for st,sig in zip(states,signs):
                for q,p in st:p[:,face]=baths;p*=sig
            for k in range(48):
                u,v=rng.normal(size=(2,48,len(fi)));alpha=np.exp(-h/2);z=(alpha*u+v)/np.sqrt(1+alpha**2)
                for st in states:
                    st[0]=step(*st[0],h,z);st[1]=step(*step(*st[1],h/2,u),h/2,v)
            for i,(st,sig) in enumerate(zip(states,signs)):
                for level,(q,p) in enumerate(st):
                    p*=sig;hs[i][level].append(obs(q,p))
        for i in range(2):
            for lev in range(2):allrows[i][lev].append(np.stack(hs[i][lev],axis=1))
    rows=[]
    for i in range(2):
        for lev in range(2):
            rr=np.concatenate(allrows[i][lev],axis=0);out=[];partial=np.zeros(chains)
            # Gibbs mirror symmetry centers both signals. Use each independent path as one unit.
            for j in range(updates+1):
                left=rr[:,:rr.shape[1]-j];right=rr[:,j:]
                cc=np.einsum('bti,btj->bij',left,right)/left.shape[1]
                signed=cc[:,0,0]-cc[:,1,1]+cc[:,0,1]-cc[:,1,0]
                asym=cc[:,0,1]-cc[:,1,0]
                partial+=signed
                if j in (0,1,3,6,12):out.append(dict(j=j,correlation=cc.mean(0).tolist(),
                    signed=float(signed.mean()),signed_se=float(signed.std(ddof=1)/np.sqrt(chains)),
                    oriented_cross=float(asym.mean()),cross_se=float(asym.std(ddof=1)/np.sqrt(chains)),
                    signed_sum=float(partial.mean()),sum_se=float(partial.std(ddof=1)/np.sqrt(chains))))
            rows.append(dict(mode=('forward','random_direction')[i],steps=(48,96)[lev],points=out))
    return dict(n=n,M=m,seed=seed,epsilon=eps,training=4096,holdout=1024,quadratic=len(lo),quartic=len(hi),
        quadrature_states=4,face_quadrature_maxerr=quadrature,ridge=.025,coefficients=co.tolist(),holdout_rms=(np.mean(fit**2,axis=0)**.5).tolist(),
        holdout_columns=['trial','T_trial_minus_b','b'],independent_chains=chains,updates=updates,rows=rows)


if __name__=='__main__':
    print(json.dumps([run(n,3,112000+n) for n in (3,5)],indent=2))
