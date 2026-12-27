"""Finite 3D board, true zero-width Taylor coefficient at the self-consistent
harmonic point. Integrate four harmonic legs to infinity in modal coordinates.
Polynomial convention x=z.T@X@z/2 plus centering. No kinetic-limit extrapolation."""
import itertools, collections, math, json
import numpy as np
from check_section_response import layer
from check_first_covariance import expm

def calc(n,M,*,bare=False,ages=(1.,),channels=False):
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
            cache[key]=dict(lam=lam,L=L[:N],R=R[:N],common=(L[N:]/M,R[N:]/M),slots=slots,Gterm=np.sum(sg*np.diag(X[N:,N:]))/(2*M),
                            stat=-np.sum(sg*np.diag(X1[N:,N:]))/(2*M))
        obj=cache[key];labels.append(obj);G0-=obj['Gterm'];static+=obj['stat']
    # B and Wick tensors are bilinear in these complex coordinates (no conjugation).
    group=np.zeros((len(ages)+1,2));imag=0.;modes=0
    if channels:
        orbit = [min(j, int((-a%M)*M+(-b%M))) for j,(a,b) in enumerate(coords)]
        names = sorted(set(orbit))
        orb = [names.index(x) for x in orbit]
        sums = np.zeros((2,len(names),len(names)))
        from check_face_band_edges import mass_groups
        axial_groups=mass_groups(M);same_mass=np.zeros(2);mass_count=0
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
        if channels:
            repeat_mass=len({axial_groups[k] for k in ks})<4
            if repeat_mass:mass_count+=mult
            ids = sorted(set(orb[k] for k in ks))
            for case in [0,1]:
                # Net source includes momentum reversal in its left slot.
                # Common source is the ordinary autocorrelation of the cubic force times p.
                left,right=[],[]
                for side,bag in [('L',left),('R',right)]:
                    parts = {i:0 for i in ids}
                    for j,kj in enumerate(ks):
                        vals = [v[side] if j!=h else (v['common'] if case else v['slots'][0])[side=='R']
                                for h,v in enumerate(d)]
                        parts[orb[kj]] += np.einsum('xi,xj,xk,xl->ijkl',*vals,optimize=True)/(4*D)
                    bag.extend(parts[i].reshape(-1) for i in ids)
                val=(np.asarray(left)*inv.reshape(-1)) @ np.asarray(right).T
                assert abs(val.imag).max()<1e-8
                piece=(1 if case else -1)*24*mult*e*e*val.real
                sums[case][np.ix_(ids,ids)] += piece
                if repeat_mass:same_mass[case]+=piece.sum()
    assert modes==D**3 and lyap<1.e-9 and imag<1e-9 and sym<1e-9
    full=group.sum(axis=1)
    if channels:
        stat=np.zeros(len(names))
        for k,x in enumerate(labels):stat[orb[k]]+=e**2*x['stat']
        net=sums[0]+np.diag(stat);common=sums[1];cross=net-common/4
        assert np.max(abs(common.sum(0)))<1e-9 and np.min(np.linalg.eigvalsh(common))>-1e-9
        assert max(np.max(abs(a-a.T)) for a in [net,common])<1e-9
        assert abs(cross.sum()-e**2*(static-full[0]))<1e-10
        return dict(n=n,M=M,representatives=names,multiplicity=[orb.count(i) for i in range(len(names))],
                    net=net.tolist(),common=common.tolist(),opposite=cross.tolist(),
                    same_mass_quartet_fraction=mass_count/modes,same_mass_quartic_net=float(same_mass[0]),
                    distinct_mass_quartic_net=float(sums[0].sum()-same_mass[0]),
                    common_row_error=float(abs(common.sum(0)).max()),
                    common_eigenvalues=np.linalg.eigvalsh(common).tolist(),
                    all_channel_total=float(cross.sum()),old_total=float(e**2*(static-full[0])),
                    off_diagonal_total=float(cross.sum()-cross.trace()))
    return dict(n=n,M=M,coupling_base=e,stiffness='bare' if bare else 'Hartree',G_harmonic=float(G0),
        static=float(static),quartic=-float(full[0]),total_per_h2=float(static-full[0]),
        age_cut=list(ages),quartic_both_arms_later=(-full[1:]).tolist(),includes_short=(-(full[0]-full[1:])).tolist(),
        marked_quartic=-float(group[0,1]),unmarked_quartic=-float(group[0,0]),
        lyapunov_error=float(lyap),interior_mixed_symmetric_error=float(sym),imaginary_error=float(imag))
if __name__=='__main__':
    print(json.dumps([calc(n,m,ages=(.25,1.,n/2)) for n,m in [(2,2),(3,2),(4,3),(5,3),(4,4)]],indent=2))
