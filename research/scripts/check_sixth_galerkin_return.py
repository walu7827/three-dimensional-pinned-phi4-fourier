"""Actual two-layer Gibbs polynomial matrices. Degree 8 is a finite
algebra test, not an approximation certified for the full DC."""
import itertools,json,math
from functools import lru_cache
import numpy as np

@lru_cache(None)
def labels():
    ix=[];cuts={}
    for deg in (2,4,6,8):
        for h in itertools.combinations_with_replacement(range(4),deg):
            a=tuple(h.count(i) for i in range(4))
            if a<(a[1],a[0],a[3],a[2]):ix.append(a)
        cuts[deg]=len(ix)
    return np.array(ix),cuts

def make(lam,eps,order):
    ix,cuts=labels();rev=[1,0,3,2];K=np.array([[2.,-1.],[-1.,2.]])
    c=np.diag(np.linalg.inv(K)).copy()
    for _ in range(100):c=np.diag(np.linalg.inv(K+np.diag(3*eps*c)))
    K=K+np.diag(3*(1-lam)*eps*c)
    q,w=np.polynomial.hermite.hermgauss(order);q=q*np.sqrt(2)
    den=w*np.exp(-(K[0,0]-2)*q**2/2-lam*eps*q**4/4)
    rho=den[:,None]*den[None,:]*np.exp(-.5*(q[:,None]-q)**2);rho/=rho.sum()
    powers=q[:,None]**np.arange(21);qm=powers.T@rho@powers
    pm=[math.prod(range(1,i,2)) if i%2==0 else 0 for i in range(21)]
    pm=np.array(pm,dtype=float)
    def moments(jx):
        si=ix[:,None,:]+jx[None,:,:]
        return qm[si[:,:,0],si[:,:,1]]*pm[si[:,:,2]]*pm[si[:,:,3]]
    def gram(jx):return 2*(moments(jx)-moments(jx[:,rev]))
    G=gram(ix);C=np.linalg.inv(np.linalg.cholesky(G)).T
    weak=0*G;vertex=0*G
    def term(mask,shift,coef,target):
        if not np.any(mask):return
        target[:,mask]+=gram(ix[mask]+shift)*coef[None,mask]
    eye=np.eye(4,dtype=int)
    for i in range(2):
        j=i+2
        term(ix[:,i]>0,-eye[i]+eye[j],-ix[:,i],weak)
        for k in range(2):term(ix[:,j]>0,-eye[j]+eye[k],K[i,k]*ix[:,j],weak)
        term(ix[:,j]>0,-eye[j]+3*eye[i],eps*ix[:,j],vertex)
        term(ix[:,j]>0,0*eye[i],ix[:,j],weak)
        term(ix[:,j]>1,-2*eye[j],-ix[:,j]*(ix[:,j]-1),weak)
    # A reflected basis polynomial has a reflected image for each chosen
    # monomial. Summing over both sites before Gram projection implements it.
    T=C.T@(weak+lam*vertex)@C;V=C.T@vertex@C
    parity=(-1.)**ix[:,2:].sum(1);p=tuple([0,0,0,2]);j=next(j for j,v in enumerate(ix) if tuple(v)==p)
    b=-.5*(C.T@G[:,j]);return T,V,parity,b,cuts

def run(e,order):
    T0,V,h,b,k=make(0,e,order);i,j,l=k[2],k[4],k[6];rows=[]
    for z in [0.,.25]:
        zero=T0+z*np.eye(len(b));u=V[i:j,:i]@np.linalg.solve(zero[:i,:i],b[:i]);u=V[j:l,i:j]@np.linalg.solve(zero[i:j,i:j],u)
        leading=float((h[j:l]*u)@np.linalg.solve(zero[j:l,j:l],u));vs=[]
        for lam in (1.,.5,.25,.125,.0625,.03125,.015625,.0078125):
            T,_,hh,b,k=make(lam,e,order);Z=T+z*np.eye(len(b))
            # Finite-basis roundoff in the nominally zero high entries of b.
            b[i:]=0.
            x=np.linalg.solve(Z[:j,:j],b[:j]);u=np.zeros_like(b);u[j:l]=T[j:l,:j]@x
            full=np.linalg.solve(Z,b);prop=np.linalg.solve(Z,u)
            direct=float(b@full-b[:j]@x);via=float((h*u)@prop);normal=float(u@prop)
            err=abs(direct-via);assert err<1.e-9 and normal<=.5+1e-8
            assert abs((b[:j]@x))<=.5+1e-8
            vs.append(dict(lambda_=lam,difference=direct,six_read=via,scaled=via/lam**4,
                           positive_self_response=normal,identity_error=err))
        assert abs(vs[-1]['scaled']-leading)<.10*abs(leading)+2e-10
        rows.append(dict(width=z,fourth_coefficient=leading,lambda_rows=vs))
    return dict(epsilon=e,quadrature=order,dimension=len(b),rows=rows)
if __name__=='__main__':print(json.dumps([run(.25,128),run(.25,160),run(.4,160)],indent=2))
