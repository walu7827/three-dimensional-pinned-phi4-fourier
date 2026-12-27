"""Exact one-column transfer moments of a conditional cubic force sum.
No stochastic sampling, no use of the zero-frequency generator."""
import json,numpy as np
def run(n,e,order):
    x,h=np.polynomial.hermite.hermgauss(order);x*=np.sqrt(2);v=np.sqrt(h*np.exp(-e*x**4/4))
    B=v[:,None]*np.exp(-(x[:,None]-x)**2/2)*v[None,:];B/=np.linalg.eigvalsh(B)[-1]
    vj=[v]
    for _ in range(n):vj.append(B@vj[-1])
    Z=v@vj[-1];c=np.array([(vj[j]*vj[n-j])@x**2/Z for j in range(n+1)])
    D=np.diff(np.eye(n+1),axis=0);K=np.eye(n+1)+D.T@D;CI=np.linalg.inv(K[1:,1:]+np.diag(3*e*c[1:]))
    def conditional_sum(reward):
        first=np.zeros_like(x);second=np.zeros_like(x)
        for j in range(n,0,-1):
            v1=B@first;v2=B@second;r=reward[j-1]
            first=r*vj[n-j]+v1;second=r*r*vj[n-j]+2*r*v1+v2
        use=(vj[n]>0)&(v>0);cm=(B@first)[use]/vj[n][use]
        return float(v@(B@second)/Z-(v[use]*vj[n][use]/Z)@cm**2)
    a=np.zeros((n,len(x)));a[0]=x
    s=conditional_sum(a);C3=conditional_sum(CI[0,:,None]*(x**3-3*c[1:,None]*x))
    err=abs(s-CI[0,0]-e**2*C3)
    assert err<2e-8,(n,e,err)
    G=np.linalg.inv(K)[1:,1:];GI=np.linalg.inv(K[1:,1:])
    wick=6*GI[0]@(G**3-(G-GI)**3)@GI[:,0]
    cc=np.diag(np.linalg.inv(K)).copy()
    for _ in range(200):
        nc=np.diag(np.linalg.inv(K+np.diag(3*e*cc)))
        if np.max(abs(nc-cc))<1e-13:break
        cc=nc.copy()
    else:raise ValueError("Hartree iteration")
    sch=np.linalg.inv(K[1:,1:]+np.diag(3*e*cc[1:]))[0,0]
    return dict(n=n,eps=e,order=order,conditional_variance=s,matched_hartree=CI[0,0],selfconsistent_hartree=sch,
                conditional_cubic=C3,zero_coupling_wick=wick,identity_error=err)
if __name__=='__main__':print(json.dumps([run(n,e,o) for n,e,o in [(6,.2,96),(6,.2,128),(8,.35,144),(16,.04,128),(16,.01,128),(16,0,128),(24,.2,128)]],indent=2))
