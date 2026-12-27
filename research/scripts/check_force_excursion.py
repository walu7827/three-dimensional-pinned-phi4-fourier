"""R109. Integrate an entire two-line return after the first Hartree segment, retaining all layer weights."""
import json
import numpy as np
from check_interior_heat import reference


def solve(n,m):
    eps=n**-.5;K,Kh,c,A,C,err=reference(n,m,eps);N=n+1;D=m*m;V=len(K);I=np.eye(2*V)
    eq,ep=I[:,:V],I[:,V:];cov=np.linalg.inv(Kh)
    Sigma=np.zeros_like(I);Sigma[:V,:V]=cov;Sigma[V:,V:]=np.eye(V);b=Sigma@eq
    theta=np.r_[np.ones(V),-np.ones(V)];ell=C@ep
    def time(s):
        if s==0:return I
        # Taylor at a small positive time and square (A is nonnormal).
        h=s/2**12;S=I.copy();term=I.copy()
        for j in range(1,13):term=term@(h*A)/j;S+=term
        for _ in range(12):S=S@S
        return S
    def matrix(s):
        S=time(s);a=S.T@eq;v=S.T@ell
        ca=b.T@a;dv=b.T@v;al=ep.T@a;be=ep.T@v
        h=(36*eps**2/m)*eq@((al*ca**2)@v.T+(2*al*ca*dv+be*ca**2)@a.T)
        return (h+h.T)/2,a,v
    inv=np.linalg.inv(I-A/8);R=2*inv-I;rs=[R]
    while np.linalg.norm(rs[-1],ord=np.inf)>1e-14:rs.append(rs[-1]@rs[-1])
    def resolvent(H):
        b=inv.T@H@inv/4
        for R in rs:b=b+R.T@b@R
        return (b+b.T)/2
    r=N//2
    def F(x):
        d=np.zeros(N);d[:r]=x;d[-r:]=-x[::-1]
        return np.diag(np.r_[np.repeat(d,D),np.zeros(V)])
    def T(H):return (3*eps*(b*(H@b)).sum(axis=0)).reshape(N,D).mean(axis=1)[:r]
    feed=[F(v) for v in np.eye(r)]
    J=np.eye(r)+np.stack([T(f) for f in feed],axis=1)
    def fourth(L,H):
        C1=L.T@Sigma@H;C2=eq.T@Sigma@H;C3=L.T@Sigma@eq
        return (6*cov**3*C1+18*cov**2*C2*C3).sum()
    rng=np.random.default_rng(10900+n);x=rng.normal(size=2*V)
    Y=theta[:,None]*ell
    records=[];chk=0.
    for s in (0.,n/2,n,2*n):
        H,a,v=matrix(s)
        # Independent cubic derivative evaluation: two centred differences along b_i after p_i derivative.
        val=0.
        for i in range(V):
            def dp(x):
                ax=x@a;vx=x@v
                return (-2*eps/m)*(3*a[V+i]*ax**2*vx+v[V+i]*ax**3).sum()
            val+=-3*eps*x[i]*(dp(x+b[:,i])-2*dp(x)+dp(x-b[:,i]))
        chk=max(chk,float(abs(x@H@x-val)))
        out=resolvent(H-F(np.linalg.solve(J,T(H))))
        free=resolvent(H);h4=out[:,V:]
        residual=-(A.T@out+out@A);defect=np.linalg.norm(residual+F(T(residual))-H)
        assert defect<1e-9 and chk<1e-9
        records.append(dict(first_segment=s,quadratic_in_norm=float(np.sqrt(2*np.trace(H@Sigma@H@Sigma))),
            integrated_fourth_out_norm=float(2*eps*np.sqrt(max(0,fourth(h4,h4)))),
            reversal_readout=float(4*eps**2/m*fourth(Y,h4)),
            free_only_reversal=float(4*eps**2/m*fourth(Y,free[:,V:])),
            integrated_equation_defect=float(defect)))
    return dict(n=n,M=m,epsilon=eps,independent_contraction_defect=chk,
           normalized_pp_storage=float(np.linalg.norm(C[V:,V:])/np.sqrt(V)),
           rows=records)


if __name__=='__main__':
    print(json.dumps([solve(n,3) for n in (3,5,8,12)],indent=2))
