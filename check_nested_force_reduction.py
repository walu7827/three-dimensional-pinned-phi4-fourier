"""Try the nonlinear sextic residual on finite Gibbs Galerkin boards. Check
the signed formula in both time directions and compare the endpoint and DC
costs. Single-column quadrature resolves degree eight, not large-slab scaling."""
import json
import numpy as np
from check_first_covariance import expm
from check_marked_force_reduction import run as coords
def run(N,e,nodes,d):
    T,H,p,j,b,match=coords(N,e,nodes,d,coordinates=True)
    face=p[:,0]+p[:,-1];odd=p.sum(1)%2==1;z=0*b
    lo=(j==2);xx=z.copy();xx[lo]=np.linalg.solve(T[np.ix_(lo,lo)],b[lo])
    u=(T@xx)*(j==4)*(p.sum(1)==0);xo=xx*odd
    def correct(v,k,tau):
        I,J=match(k);S=H[np.ix_(I,I)]
        a=np.linalg.solve(J,v[I]);f=np.linalg.solve(S,a-expm(-tau*S)@a)/tau
        h=np.linalg.solve(S,a-f)
        y=z.copy();y[I]=J@h
        av=z.copy();av[I]=J@f
        comm=T@y;comm[I]-=J@(S@h)
        return y,av-comm
    tau=e**-1.2;y,r=correct(u,4,tau);s6=r*(j==6)
    yy,rr=correct(s6,6,1/e);rnew=r-s6+rr
    error=max(abs(u-T@(y+yy)-rnew))
    assert error<2e-11
    F=lambda x:float(np.sqrt(np.dot(face,x*x)))
    def W(v):return v@np.linalg.solve(T,v)
    def chk(v,w,budget):
        delta=abs(np.sqrt(W(v))-np.sqrt(W(w)))
        assert delta<=budget+1e-10
        return dict(change=float(delta),bound=budget)
    xe=xx-xo;uo=(T@xx-b)*odd
    assert max(abs(T@xx-b-uo-u))<2e-10
    G2=.5-b@xx;rows=[]
    for t in [N-1.,4*(N-1.)]:
        A=expm(-t*T);J=np.linalg.solve(T,np.eye(len(b)) - np.linalg.solve(T,np.eye(len(b))-A)/t)
        bar=np.linalg.solve(T,np.eye(len(b))-A)/t
        # Bilateral path covariance with the odd endpoint difference.
        def pair(s,v):return .5*(s@J@v+v@J@s)
        def ep(v):return (v@bar@xo-xo@bar@v)/2
        annih=pair(u,odd*s6)+ep(odd*s6)
        assert abs(annih)<1e-10
        def endvar(v):return v@(v-A@v)/t
        def integral_end(v,f):return (v@bar@f-f@bar@v)/2
        heat=.5-pair(b,b)
        heat_end=(b@bar@xe+xe@bar@b)/2;heat_odd=(b@J@uo-uo@J@b)/2
        Vcorr=heat+endvar(xe)+pair(uo,uo)+2*integral_end(uo,xe)-2*(heat_end+heat_odd)
        Zcorr=pair(u,u)+endvar(xo)+2*integral_end(u,xo)
        assert abs(Vcorr+Zcorr-G2)<5e-12
        rows.append(dict(t=t,budget_error=float(Vcorr+Zcorr-G2),full_sixth_with_completed_position=float(pair(u,s6)+ep(s6)),
            odd_sixth_with_completed_position=float(annih),even_sixth_self=float(pair(s6*(~odd),s6*(~odd)))))
    R=np.linalg.inv(T);signed=(b@R@uo-uo@R@b)/2
    dc_error=.5-b@R@b+uo@R@uo-2*signed+u@R@u-G2
    assert abs(dc_error)<5e-12
    return dict(layers=N,epsilon=e,degree=d,dc_budget_error=float(dc_error),nodes=nodes,first_window=tau,second_window=1/e,
        original_norm=float(np.linalg.norm(u)),six_norm=float(np.linalg.norm(s6)),
        six_even_norm=float(np.linalg.norm(s6*(~odd))),second_residual_by_degree={str(k):float(np.linalg.norm(rr[j==k])) for k in (4,6,8)},
        full_to_two_stage_dc=chk(u,rnew,F(y+yy)),six_to_second_residual_dc=chk(s6,rr,F(yy)),
        identity_error=float(error),windows=rows)
if __name__=='__main__':print(json.dumps([run(*a) for a in [(2,.07,80,8),(2,.07,112,8),(3,.12,96,6)]],indent=2))
