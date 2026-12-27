"""Finite algebra diagnostic for (175), (195) and (198).

Use the n=M=1 degenerate slab, solely to check the polynomial identities.
Compute actual orthogonal projections by independent Gibbs quadrature.
Compare the linear terms on a generic symmetric rank-one degree-six input.
"""
import itertools
import json
import math
import numpy as np


def powers(d):
    return [a for a in itertools.product(range(d+1),repeat=4) if sum(a)==d]


blocks = [powers(d) for d in (0,2,4,6)]
indices = sum(blocks,[])
where = {a:i for i,a in enumerate(indices)}
sizes = [len(b) for b in blocks]
s4 = slice(sum(sizes[:2]),sum(sizes[:3]))
s6 = slice(sum(sizes[:3]),len(indices))
factor = np.array([np.prod([math.factorial(i) for i in a]) for a in indices])


def product_row(*vectors):
    # Coefficients of a product of linear forms in the normalized top basis.
    poly={(0,)*4:1.}
    for v in vectors:
        new={}
        for a,c in poly.items():
            for j,x in enumerate(v):
                b=list(a)
                b[j]+=1
                b=tuple(b)
                new[b]=new.get(b,0.)+x*c
        poly=new
    return np.array([poly.get(a,0.) for a in indices])*np.sqrt(factor)


def normal_rule(n):
    z,w=np.polynomial.hermite.hermgauss(n)
    return z*np.sqrt(2),w/np.sqrt(np.pi)


def verify(eps,order):
    K=np.array([[2.,-1.],[-1.,2.]])
    c=np.ones(2)
    for _ in range(100):
        KH=K+np.diag(3*eps*c)
        nxt=np.diag(np.linalg.inv(KH))
        if np.max(abs(nxt-c))<1.e-15:
            break
        c=nxt
    else:
        raise RuntimeError('mass')
    val,V=np.linalg.eigh(KH)
    root=(V*np.sqrt(val))@V.T
    inv=(V/np.sqrt(val))@V.T
    a=np.c_[inv,np.zeros((2,2))]
    b=np.c_[np.zeros((2,2)),np.eye(2)]
    C=np.block([[np.zeros((2,2)),root],[-root,-np.eye(2)]])
    z,w=normal_rule(order)
    p,h=normal_rule(8)
    x=np.stack(np.meshgrid(z,z,p,p,indexing='ij'),axis=-1).reshape(-1,4)
    q=x@a.T
    wt=np.einsum('i,j,k,l->ijkl',w,w,h,h).ravel()
    wt*=np.exp(-eps*np.sum(q**4/4-1.5*c*q**2,axis=1))
    wt/=wt.sum()
    # Direct generator in the actual variables. No Wick contraction here.
    drift=np.c_[x[:,2:]@root,-q@K-eps*q**3-x[:,2:]]
    he=[np.ones_like(x),x]
    for k in range(1,6):
        he.append((x*he[k]-np.sqrt(k)*he[k-1])/np.sqrt(k+1))
    H=np.empty((len(x),len(indices)))
    LH=np.zeros_like(H)
    for col,alpha in enumerate(indices):
        H[:,col]=np.prod([he[k][:,j] for j,k in enumerate(alpha)],axis=0)
        for j,k in enumerate(alpha):
            if k:
                reduced=list(alpha)
                reduced[j]-=1
                grad=np.prod([he[m][:,i] for i,m in enumerate(reduced)],axis=0)
                LH[:,col]+=np.sqrt(k)*drift[:,j]*grad
            if j>=2 and k>=2:
                reduced=list(alpha)
                reduced[j]-=2
                LH[:,col]+=np.sqrt(k*(k-1))*H[:,where[tuple(reduced)]]
    cov=H.T@(wt[:,None]*H)
    form=H.T@(wt[:,None]*LH)

    def orth(sl):
        basis=np.eye(len(indices))[:,sl]
        basis[:sl.start]=-np.linalg.solve(cov[:sl.start,:sl.start],cov[:sl.start,sl])
        return basis

    def project(test,mat,vec):
        return np.linalg.solve(test.T@cov@test,test.T@mat@vec)

    O4,O6=orth(s4),orth(s6)
    v=np.array([0.4,-0.2,0.3,0.7])
    v/=np.linalg.norm(v)
    top=product_row(*([v]*6))
    ortho=O6@top[s6]
    diag=project(O6,form,ortho)
    lower=project(O4,form,ortho)
    # Generate the real Appell polynomial along v directly by its moments.
    y=x@v
    mom=[wt@(y**k) for k in range(7)]
    A=[np.ones_like(y)]
    for k in range(1,7):
        A.append(y**k-sum(math.comb(k,j)*mom[j]*A[k-j] for j in range(1,k+1)))
    app=np.linalg.solve(O4.T@cov@O4,O4.T@(H.T@(wt*A[6])))
    base=6*product_row(C.T@v,*([v]*5))[s6]
    predicted_diag=sum(-90*(ai@v)*(bi@v)*product_row(ai,ai,*([v]*4))[s6]
                       for ai,bi in zip(a,b))
    predicted_lower=sum(120*(ai@v)**3*product_row(bi,v,v,v)[s4]
                        for ai,bi in zip(a,b))
    predicted_app=sum(-120*(ai@v)**3*product_row(ai,v,v,v)[s4] for ai in a)
    def relative(actual,pred):
        return float(np.linalg.norm(actual-eps*pred)/np.linalg.norm(eps*pred))
    return dict(epsilon=eps,position_order=order,momentum_order=8,
                diagonal=relative(diag-base,predicted_diag),
                lowering=relative(lower,predicted_lower),
                appell_to_four=relative(app,predicted_app),
                projected_gram_defect=float(np.max(abs(cov[:s6.start]@O6))))


if __name__=='__main__':
    result=[verify(2.**(-k),order) for order in (14,20) for k in (5,7,9)]
    for key in ('diagonal','lowering','appell_to_four'):
        assert result[-1][key] < 0.02
        assert result[-1][key] < 0.1*result[-3][key]
        assert abs(result[-1][key]-result[2][key])<1.e-6
    print(json.dumps(result,indent=2))
