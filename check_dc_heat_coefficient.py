"""Finite 3D board, true zero-width Taylor coefficient at the self-consistent
harmonic point. Integrate four harmonic legs to infinity in modal coordinates.
Polynomial convention x=z.T@X@z/2 plus centering. No kinetic-limit extrapolation."""
import itertools, collections, math, json
import numpy as np
from check_section_response import layer
from check_first_covariance import expm

def calc(n,M,*,bare=False,ages=(1.,)):
    K,e,_,H=layer(n,M);D=M*M;N=n+1
    if bare:H=K
    C=np.linalg.inv(H);i=np.eye(N);z=i*0
    sg=np.zeros(N);sg[0]=1;sg[-1]=-1;P=np.diag(abs(sg));B=np.block([[z,z],[z,np.diag(sg)/M]])
    Dk=-6*C**3;coords=np.indices((M,M)).reshape(2,-1).T
    labels=[];cache={};G0=.5;static=0.;lyap=0.;sym=0.
    for k in coords:
        f=np.kron(i,np.exp(2j*np.pi*(coords@k)/M)[:,None]/M)
        h=(f.conj().T@H@f).real;dh=(f.conj().T@Dk@f).real
        key=(tuple(np.round(h.diagonal(),11)),tuple(np.round(dh.ravel(),11)))
        if key not in cache:
            A=np.block([[z,i],[-h,-P]])
            lam,V=np.linalg.eig(A);U=np.linalg.inv(V)
            assert lam.real.max()<-1.e-10 and np.linalg.cond(V)<1e5
            def solve(Z):return (U.T@(-(V.T@Z@V)/(lam[:,None]+lam))@U).real
            X=solve(B);da=np.block([[z,z],[-dh,z]]);X1=solve(da.T@X+X@da)
            lyap=max(lyap,np.max(abs(A.T@X+X@A+B)),np.max(abs(A.T@X1+X1@A+da.T@X+X@da)))
            cv=np.block([[np.linalg.inv(h),z],[z,i]])
            L=cv@U.T;R=V;slots=[]
            for t in [0.,*ages]:
                E=expm(A*t);late=E.T@X@E
                left=late[N:].copy();left[:,N:]*=-1
                slots.append((left@L,late[N:]@R))
            inside=np.arange(1,N-1)
            sym=max(sym,np.max(abs((X[N:,:N]+X[N:,:N].T)[np.ix_(inside,inside)]),initial=0))
            cache[key]=dict(lam=lam,L=L[:N],R=R[:N],slots=slots,Gterm=np.sum(sg*np.diag(X[N:,N:]))/(2*M),
                            stat=-np.sum(sg*np.diag(X1[N:,N:]))/(2*M))
        obj=cache[key];labels.append(obj);G0-=obj['Gterm'];static+=obj['stat']
    # B and Wick tensors are bilinear in these complex coordinates (no conjugation).
    group=np.zeros((len(ages)+1,2));imag=0.;modes=0
    for ks in itertools.combinations_with_replacement(range(D),4):
        k=coords[np.array(ks)]
        if np.any(k.sum(axis=0)%M):continue
        d=[labels[a] for a in ks];lam=[v['lam'] for v in d]
        inv=-1/(lam[0][:,None,None,None]+lam[1][None,:,None,None]+lam[2][None,None,:,None]+lam[3][None,None,None,:])
        mult=24//math.prod(math.factorial(v) for v in collections.Counter(ks).values())
        modes+=mult
        marked=any(np.all((k[a]-k[b])%M==0) or np.all((k[a]+k[b])%M==0) for a,b in itertools.combinations(range(4),2))
        def tensor(side,s):
            arr=0
            for a in range(4):
                vals=[v[side] if j!=a else v['slots'][s][side=='R'] for j,v in enumerate(d)]
                arr=arr+np.einsum('xi,xj,xk,xl->ijkl',*vals,optimize=True)
            return arr/(4*D)
        for s in range(len(ages)+1):
            v=24*mult*np.sum(tensor('L',s)*inv*tensor('R',s))
            group[s,int(marked)]+=v.real;imag=max(imag,abs(v.imag))
    assert modes==D**3 and lyap<1.e-9 and imag<1e-9 and sym<1e-9
    full=group.sum(axis=1)
    return dict(n=n,M=M,coupling_base=e,stiffness='bare' if bare else 'Hartree',G_harmonic=float(G0),
        static=float(static),quartic=-float(full[0]),total_per_h2=float(static-full[0]),
        age_cut=list(ages),quartic_both_arms_later=(-full[1:]).tolist(),includes_short=(-(full[0]-full[1:])).tolist(),
        marked_quartic=-float(group[0,1]),unmarked_quartic=-float(group[0,0]),
        lyapunov_error=float(lyap),interior_mixed_symmetric_error=float(sym),imaginary_error=float(imag))
if __name__=='__main__':
    print(json.dumps([calc(n,m,ages=(.25,1.,n/2)) for n,m in [(2,2),(3,2),(4,3),(5,3),(4,4)]],indent=2))
