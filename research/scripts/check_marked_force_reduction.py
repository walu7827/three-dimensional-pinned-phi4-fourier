"""One column, true Gibbs Galerkin vs independently normalized Hartree chaos.
Check the boundary cost, residual and infinite-time energy identity in finite
matrices. No transverse sparsity or infinite-dimensional conclusion is tested."""
import functools,json
import numpy as np
from check_layer_momentum_return import model,powers
from check_first_covariance import expm
def run(N,e,nodes,d,*,coordinates=False):
    q=powers(N,d);qs=np.sum(q,axis=1); I=np.eye(N);L=np.diff(I,axis=0).T@np.diff(I,axis=0)
    c=np.ones(N)*.4
    for _ in range(120):
        h=np.diag(np.linalg.inv(I+L+3*e*np.diag(c)))
        if np.max(abs(c-h))<1e-14: break
        c=(c+h)/2
    H,p0,j0,_=model(N,0.,nodes,d,added_pin=3*e*c)
    T,p,j,b=model(N,e,nodes,d)
    assert (p0==p).all() and (j==j0).all()
    def ch(h,add):
        x,w=np.polynomial.hermite.hermgauss(nodes);x*=np.sqrt(2)
        base=w*np.exp(-h*x**4/4);edge=np.exp(-(x[:,None]-x)**2/2)
        vec=np.array([base*np.exp(-v*x*x/2)*x**np.arange(2*d+1)[:,None] for v in add])
        @functools.lru_cache(None)
        def raw(k):
            v=vec[0,k[0]]
            for i in range(1,N):v=(v@edge)*vec[i,k[i]]
            return v.sum()
        z=raw((0,)*N)
        return np.linalg.cholesky(np.array([[raw(tuple(x+y for x,y in zip(a,b)))/z for b in q] for a in q]))
    C=ch(e,np.zeros(N)).T@np.linalg.inv(ch(0.,3*e*c).T)
    def match(k):
        ii=np.flatnonzero(j==k);J=np.zeros((len(ii),len(ii)))
        for mom in set(map(tuple,p[ii])):
            ix=np.flatnonzero(np.all(p[ii]==mom,axis=1));iq=np.flatnonzero(qs==k-sum(mom))
            J[np.ix_(ix,ix)]=C[np.ix_(iq,iq)]
        return ii,J
    if coordinates:return T,H,p,j,b,match
    ii,J=match(4)
    low=(j==2);xx=np.linalg.solve(T[np.ix_(low,low)],b[low])
    w=(T[np.ix_(ii,low)]@xx)*(p[ii].sum(1)==0)
    a=np.linalg.solve(J,w);H4=H[np.ix_(ii,ii)];tau=1/e
    av=np.linalg.solve(H4,a-expm(-tau*H4)@a)/tau
    yH=np.linalg.solve(H4,a-av)
    y=np.zeros(len(b));y[ii]=J@yH
    jv=y*0;jv[ii]=w
    rr=y*0;rr[ii]=J@av+J@(H4@yH);rr-=T@y
    F=np.sqrt(p[:,0]+p[:,-1]);yy=y@T@y
    assert abs(yy-np.linalg.norm(F*y)**2)<1e-10 and max(abs(jv-T@y-rr))<2e-11
    vv=jv@np.linalg.solve(T,jv);rvar=rr@np.linalg.solve(T,rr)
    assert abs(np.sqrt(vv)-np.sqrt(rvar))<=np.sqrt(yy)+1e-10
    return dict(layers=N,epsilon=e,quadrature_nodes=nodes,degree=d,source_norm=float(np.linalg.norm(w)),
        quartic_commutator_norm=float(np.linalg.norm((T@y)[ii]-J@(H4@yH))),residual_by_degree={str(k):float(np.linalg.norm(rr[j==k])) for k in range(2,d+1,2)},
        face_cost=float(np.sqrt(yy)),source_sqrt_dc=float(np.sqrt(vv)),residual_sqrt_dc=float(np.sqrt(rvar)),
        identity_error=float(np.max(abs(jv-T@y-rr))))
if __name__=='__main__':print(json.dumps([run(*s) for s in [(3,.06,82,4),(3,.06,106,4),(3,.06,92,6),(4,.13,96,4)]],indent=2))
