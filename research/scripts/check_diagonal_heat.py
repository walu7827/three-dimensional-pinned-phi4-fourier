"""Finite Gibbs Galerkin. Construct the cubic-force covariance, quartic shear,
uncorrected cuts and their DC independently. One transverse column."""
import functools, json
import numpy as np
from check_layer_momentum_return import powers,model
from check_first_covariance import expm

def run(N,e,nodes,d,*,basis_only=False):
    T,p,j,b=model(N,e,nodes,d)
    xs,ws=np.polynomial.hermite.hermgauss(nodes); xs*=2**.5;ws*=np.exp(-e*xs**4/4)
    link=np.exp(-.5*(xs-xs[:,None])**2)
    @functools.lru_cache(None)
    def raw(key):
        v=ws*xs**key[0]
        for k in key[1:]:v=(v@link)*ws*xs**k
        return v.sum()
    def mu(s):return raw(tuple(s))/raw((0,)*N)
    q=powers(N,d); q2=np.array(q);I=np.eye(N,dtype=int)
    cov=np.array([[mu(a+h) for a in I] for h in I])
    mix=np.array([[mu(3*a+h) for h in I] for a in I])
    h1=np.linalg.solve(cov,mix.T).T
    c3=np.array([[mu(3*a+3*h) for h in I] for a in I])-h1@mix.T
    ibp=np.max(abs(h1-3*np.diag(cov.diagonal())+e*c3))
    idx=np.arange(N);c3[idx,idx]=0
    assert ibp<2e-9
    gram=np.array([[mu(a+h) for a in q2] for h in q2]);L=np.linalg.cholesky(gram)
    loc={tuple(t):i for i,t in enumerate(q)}
    def embed(pol,mom):
        a=np.zeros(len(q))
        for k,v in pol:a[loc[tuple(k)]]+=v
        y=np.zeros(len(b));qs=q2.sum(1)
        mask=(qs+sum(mom)<=d)&((qs+sum(mom))%2==0)&(qs+sum(mom)>0)
        y[np.all(p==mom,axis=1)]=(L.T@a)[mask]
        return y
    if basis_only:
        return T,p,j,b,cov,h1,I,embed
    D=np.column_stack([embed([(0*I[i],1)],2*I[i]) for i in idx]);W=(T@D)*(j==4)[:,None]
    F=np.column_stack([embed([(4*I[i],-np.sqrt(2)*e/4),(2*I[i],e*h1[i,i]/np.sqrt(2))],0*I[i]) for i in idx])
    E=np.column_stack([embed([(I[k],np.sqrt(2)*e**2*c3[i,k]) for k in idx],I[i]) for i in idx])
    assert np.max(abs(W-T@F-E))<3e-9
    def skew(X):return X-X.T
    def obs(A,z=0):
        return b@np.linalg.solve(A+z*np.eye(len(T)),b)
    y=np.linalg.solve(T,b);m=b@y
    ea=(D.T@b);er=E@ea;w=W@ea
    x=er@y;v=er@np.linalg.solve(T,er);cut=T-skew(np.outer(w,b))
    direct=obs(cut);pred=m/((1+x)**2+m*v)
    G=.5-m
    adj=embed([(I[1],1)],I[0])@y
    assert abs(adj-G)<1e-10 and abs(direct-pred)<1.e-10
    rows=[]
    for chosen in [[0,N-1],list(idx)]:
        f,dd,ee,ww=[a[:,chosen] for a in [F,D,E,W]]
        V=np.eye(len(T))-f@dd.T
        rawcut=T-skew(ww@dd.T);exact=rawcut+skew(ee@dd.T)
        delta=np.max(abs(V.T@T@V-exact))
        assert delta<3e-9 and abs(obs(exact)-m)<1e-10
        entry=dict(sites=list(map(int,chosen)),congruence_error=float(delta),dc=float(.5-obs(rawcut)),corrected_dc=float(.5-obs(exact)),widths=[])
        for z in [.05,.23]:
            inv=np.eye(len(b))+f@dd.T
            a=obs(rawcut,z);aux=T-skew(ee@dd.T)
            zz=b@np.linalg.solve(aux+z*(inv.T@inv),b)
            assert abs(a-zz)<1e-10
            entry['widths'].append(dict(z=z,cut=float(.5-a),corrected=float(.5-obs(exact,z)),physical=float(.5-obs(T,z))))
        if N==3 and d==4:
            def J(A,t):
                u=np.linalg.solve(A,b)
                return b@(u-np.linalg.solve(A,u-expm(-t*A)@u)/t)
            entry['windows']=[dict(t=t,physical=float(.5-J(T,t)),cut=float(.5-J(rawcut,t))) for t in [3.,15.,60.]]
        rows.append(entry)
    return dict(layers=N,eps=e,nodes=nodes,degree=d,ibp_error=float(ibp),split_error=float(np.max(abs(W-T@F-E))),
        physical_G=float(G),adjacent_moment=float(adj),x=float(x),d_scalar=float(v),heat_change=float(m-direct),
        predicted_heat_change=float(m-pred),linearized=float(2*m*x),rows=rows)
if __name__=='__main__':
    print(json.dumps([run(*k) for k in [(3,.025,84,4),(3,.05,94,4),(3,.1,100,4),(4,.18,108,4),(3,.1,112,6)]],indent=2))
