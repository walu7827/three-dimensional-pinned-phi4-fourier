"""R122: exact Gibbs polynomial regressions on a face, checked against the
full conditional variance by transfer quadrature. Dynamics uses R121 Galerkin."""
import json,numpy as np
from check_section_resistance import board

def gates(n,eps,order):
    def extension(q,p,E,ends,add,mul,pair,T):
        q2=[mul(v,v) for v in q]
        z=[q[0],mul(q[0],q2[0])]
        C=np.array([[pair(a,b) for b in z] for a in z])
        coeff=np.linalg.solve(C,[pair(a,q[1]) for a in z])
        def face(i,j):
            c,d=coeff
            m=add((q[i],c),(mul(q[i],q2[i]),d))
            prim=add((q2[i],c/2),(mul(q2[i],q2[i]),d/4))
            return mul(p[i],add((q[j],1),(m,-1))),prim
        L,P=face(0,1);R,S=face(-1,-2)
        l=add((L,-.5),(R,.5))
        KL=add((q2[0],-.25),(q2[1],.25),(mul(q[0],q[1]),-.5))
        KR=add((q2[-2],-.25),(q2[-1],.25),(mul(q[-2],q[-1]),.5))
        k=add((E[0],.5),(KL,-.5),(E[-1],-.5),(KR,-.5),(ends,-1),(P,-.5),(S,.5))
        v=add((T(l),1),(l,-1))
        def check(A,extra,b,psi,e):
            l0,k0,v0=extra.T
            c=1/(l0@l0);rc=2+c;X=2*e+c*(l0-k0);w=2*b+c*v0
            phi=psi+w;I=np.eye(len(A));norm=np.linalg.norm
            err=max(norm(A@e-b),norm(A.T@e-b),norm(A@k0-l0),norm(A.T@k0+l0),
                    norm(A@X-w),abs(psi@X+rc),abs(w@X-rc))
            rows=[]
            for z in (.1,.02,.002,1e-5):
                R=np.linalg.inv(A+z*I);old=psi@R@psi;new=phi@R@phi
                exact=old-rc-z*(2*psi+w)@R@X
                err=max(err,abs(exact-new))
                rows.append(dict(z=z,original=old,residual=new,contact=rc,finite_width_difference=old-new-rc))
            G=np.linalg.pinv(A,rcond=1e-12);old=psi@G@psi;new=phi@G@phi
            err=max(err,abs(old-new-rc))
            vals=[]
            grid,weights=np.polynomial.legendre.leggauss(12)
            for radius in (.01,1e-4,1e-5):
                mean=np.zeros(4)
                for x,weight in zip(grid,weights):
                    z=1e-9+1j*radius*(1+x)/2
                    rs=np.linalg.solve(A+z*I,np.column_stack([psi,phi,w]))
                    mean+=weight/2*np.array([psi@rs[:,0],phi@rs[:,1],w@rs[:,2],phi@rs[:,2]]).real
                err=max(err,abs(mean[0]-mean[1]-mean[2]+2*mean[3]))
                vals.append(dict(radius=radius,pi_density_total_residual_contact_cross=mean.tolist()))
            assert err<4e-7,err
            return dict(n=n,M=1,epsilon=eps,order=order,cubic_conditional_fit=coeff.tolist(),
                        contact=rc,original_dc=old,residual_dc=new,max_error=err,rows=rows,spectral_windows=vals)
        return [l,k,v],check
    r=board(n,eps,order,extension=extension)
    x,w=np.polynomial.hermite.hermgauss(order);x*=np.sqrt(2);v=np.sqrt(w*np.exp(-eps*x**4/4))
    d=x[None,:]-x[:,None];B=v[:,None]*np.exp(-d*d/2)*v[None,:]
    B/=np.linalg.eigvalsh(B)[-1]
    v1=np.linalg.matrix_power(B,n-1)@v
    joint=v[:,None]*B*v1[None,:];joint/=joint.sum()
    # Very far tails of the quadrature can have zero marginal in float64.
    keep=joint.sum(1)>0;j=joint[keep];m=j@x/j.sum(1)
    s=(j*(x[None,:]-m[:,None])**2).sum()
    r.update(exact_conditional_variance=s,exact_static_contact=2+2/s)
    assert r['contact']<=r['exact_static_contact']+1e-10
    return r
if __name__=='__main__':print(json.dumps([gates(6,.2,96),gates(6,.2,128),gates(8,.35,144)],indent=2))
