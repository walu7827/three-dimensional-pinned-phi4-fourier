"""R118. True Gibbs polynomial compressions through 8, one transverse site.
Raw drift, Gaussian momentum Hermites, position transfer integral and face
dissipation independently verify the boundary source at degree 4 and 6."""
import json,itertools,functools,math
import numpy as np
def run(e,order):
    N=2;n=1
    nodes,weights=np.polynomial.hermite.hermgauss(order);q=nodes*np.sqrt(2);w=weights*np.exp(-e*q**4/4)
    rho=w[:,None]*w[None,:]*np.exp(-.5*(q[:,None]-q)**2);rho/=rho.sum()
    powers=q[:,None]**np.arange(21);qm=powers.T@rho@powers
    def mom(z):
        if z[2]%2 or z[3]%2:return 0.
        return qm[z[0],z[1]]*math.prod(range(1,z[2],2))*math.prod(range(1,z[3],2))
    def pol(a):
        out={a:1};m=(a[1],a[0],a[3],a[2]);out[m]=-1;return out
    bs=[];cuts={}
    for deg in (2,4,6,8):
        for i in itertools.combinations_with_replacement(range(4),deg):
            a=tuple(i.count(k) for k in range(4));m=(a[1],a[0],a[3],a[2])
            if a<m:bs.append(pol(a))
        cuts[deg]=len(bs)
    b=len(bs)
    @functools.lru_cache(None)
    def inner(z,v):return mom(tuple(x+y for x,y in zip(z,v)))
    def dot(a,b):return sum(c*d*inner(z,v) for z,c in a.items() for v,d in b.items())
    def shift(z,**kw):
        out=list(z)
        for i,delta in kw.items():out[int(i)]+=delta
        return tuple(out)
    def apply(f):
        r={};K=np.array([[2.,-1.],[-1.,2.]])
        def add(z,c):r[z]=r.get(z,0)+c
        for z,h in f.items():
            for i in range(2):
                p=i+2
                if z[i]:add(shift(z,**{str(i):-1,str(p):1}),-h*z[i])
                if not z[p]:continue
                y=shift(z,**{str(p):-1})
                for j in range(2):add(shift(y,**{str(j):1}),h*z[p]*K[i,j])
                add(shift(y,**{str(i):3}),e*h*z[p]);add(z,h*z[p])
                if z[p]>1:add(shift(y,**{str(p):-1}),-h*z[p]*(z[p]-1))
        return r
    G=np.array([[dot(f,h) for h in bs] for f in bs]);V=np.linalg.inv(np.linalg.cholesky(G)).T
    weak=np.array([[dot(f,h) for h in map(apply,bs)] for f in bs]);A=V.T@weak@V
    parity=np.diag([(-1.)**sum(next(iter(p))[2:]) for p in bs])
    face={(0,0,2,0):.5,(0,0,0,2):-.5}
    B=V.T@np.array([dot(f,face) for f in bs]);qcov=qm[1,1];S=np.array([[qm[2,0],qcov],[qcov,qm[0,2]]])
    K=np.array([[2.,-1.],[-1.,2.]])
    # 4*(epsilon*q_i^3+(K-Sigma^{-1})q)_i He_3(p_i), in the signed slab.
    leak={};adj=K-np.linalg.inv(S)
    for i,sg in [(0,1),(1,-1)]:
        for j,c,pow0 in [(i,e,3)]+[(j,adj[i,j],1) for j in range(2)]:
            for pow1,h in [(3,1),(1,-3)]:
                z=[0]*4;z[j]=pow0;z[i+2]=pow1;z=tuple(z)
                leak[z]=leak.get(z,0)+4*sg*c*h
    test={(0,0,4,0):1.,(0,0,0,4):-1.,(0,0,2,0):-6.,(0,0,0,2):6.}
    vec=lambda f:V.T@np.array([dot(a,f) for a in bs])
    # Energy difference with weights +/-1/2. The shared bond cancels.
    storage=vec({(2,0,0,0):.25,(0,2,0,0):-.25,(4,0,0,0):e/8,(0,4,0,0):-e/8,
                 (0,0,2,0):.25,(0,0,0,2):-.25})
    current=vec({(1,0,1,0):.5,(1,0,0,1):.5,(0,1,1,0):-.5,(0,1,0,1):-.5})
    cuterr=float(np.linalg.norm(A@storage-B-current))
    proj=A@vec(test);proj[:cuts[4]]=0
    source_err=float(np.linalg.norm(proj-vec(leak)))
    err=max(source_err,cuterr,np.linalg.norm(A.T-parity@A@parity,2))
    rows=[];sharp=[]
    for deg in (4,6):
        k=cuts[deg];end=cuts[deg+2]
        for lam,r in ((.7,.02),(.09,.002),(.012,.0003)):
            s=.00001;T=A+s*np.eye(b)-1j*r*parity
            x=np.zeros(b,dtype=complex);x[:k]=np.linalg.solve(A[:k,:k]+lam*np.eye(k)-1j*r*parity[:k,:k],-B[:k])
            leak0=np.zeros_like(x);leak0[k:end]=A[k:end,:k]@x[:k]
            rem=(lam-s)*x-leak0
            pay=np.linalg.norm(np.linalg.solve(T,-B)-x-np.linalg.solve(T,rem))
            err=max(err,pay,np.linalg.norm((A@x)[end:]))
            hnorm=2**-.5
            assert 2*np.sqrt(lam)*np.linalg.norm(x)<=hnorm+1e-8
            rows.append(dict(degree=deg,width=lam,r=r,solution=float(np.linalg.norm(x)),
                   stopped_source=float((lam-s)*np.linalg.norm(x)),higher=float(np.linalg.norm(leak0)),balance=float(pay)))
        J=(A[:k,:k]+s*np.eye(k))@parity[:k,:k]
        t,Q=np.linalg.eigh((J+J.T)/2);mags=np.sort(abs(t))
        for cut in (mags[0]/2,1.01*mags[len(t)//5]):
            keep=abs(t)>cut
            lo=Q[:,~keep]@(Q[:,~keep].T@(-B[:k]))
            loc=Q[:,~keep]@(Q[:,~keep].T@current[:k])
            loc_gap=np.linalg.norm(loc-lo)
            assert loc_gap<=(cut+s)*np.linalg.norm(storage)+1e-8
            for r in (.0003,.04):
                x=np.zeros(b,dtype=complex)
                x[:k]=parity[:k,:k]@(Q[:,keep]@((Q[:,keep].T@(-B[:k]))/(t[keep]-1j*r)))
                g=np.zeros(b,dtype=complex);g[:k]=lo;g[k:end]=-A[k:end,:k]@x[:k]
                true=A+s*np.eye(b)-1j*r*parity
                gap=float(np.linalg.norm(np.linalg.solve(true,-B)-x-np.linalg.solve(true,g)))
                err=max(err,gap)
                assert np.linalg.norm(lo)<=2**-.5*np.sqrt(cut)+1e-7
                sharp.append(dict(degree=deg,threshold=float(cut),r=r,retained_slow=int(sum(~keep)),
                         slow_norm=float(np.linalg.norm(lo)),cut_minus_face_slow=float(loc_gap),fast_trial=float(np.linalg.norm(x)),balance=gap))
    resolved=err<5e-8
    if order>=144: assert resolved,(e,order,err)
    return dict(n=1,M=1,epsilon=e,order=order,met_full_matrix_tolerance=bool(resolved),dimensions=cuts,highest_source_error=source_err,conservation_error=cuterr,
                norm_of_sixth_test=float(np.linalg.norm(vec(leak))),max_error=float(err),rows=rows,sharp=sharp)
if __name__=='__main__':print(json.dumps([run(e,o) for e,o in [(.2,80),(.2,112),(.2,144),(.45,112),(.45,144),(.45,176)]],indent=2))
