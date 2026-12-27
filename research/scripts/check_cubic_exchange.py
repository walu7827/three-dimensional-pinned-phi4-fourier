"""Two shell sites, two exterior sites. Exact (to quadrature) true polynomial grades,
conditional integration, physical 4->6 matrix and its zero-width heat response."""
import json
from functools import lru_cache
import numpy as np
from check_layer_momentum_return import powers,model


def run(e, nodes, *, return_matrices=False):
    n=4
    x,w=np.polynomial.hermite.hermgauss(nodes);x*=np.sqrt(2);w*=np.exp(-e*x**4/4)
    link=np.exp(-.5*(x[:,None]-x)**2);cell=(x[None,:]**np.arange(13)[:,None]*w)@link
    a=w*cell[0];pi=a[:,None]*a[None,:]*link;pi/=pi.sum();cell=cell/cell[:1]
    q=powers(n,6);deg=np.array(list(map(sum,q)));Q={t:i for i,t in enumerate(q)}
    def cond(t):
        i,j,k,l=t
        return (cell[i]*x**j)[:,None]*(cell[l]*x**k)
    @lru_cache(None)
    def mean(t):return 0. if sum(t)%2 else float((pi*cond(t)).sum())
    G=np.array([[mean(tuple(i+j for i,j in zip(t,u))) for u in q] for t in q])
    L=np.linalg.cholesky(G);C=np.linalg.inv(L).T;R=np.stack([cond(t).ravel() for t in q],axis=1)
    K=np.eye(n)+np.diff(np.eye(n),axis=0).T@np.diff(np.eye(n),axis=0)
    c=np.diag(np.linalg.inv(K))
    for _ in range(100):c=.5*(c+np.diag(np.linalg.inv(K+3*e*np.diag(c))))
    kh=K+3*e*np.diag(c)
    T,p,j,b=model(4,e,nodes)
    i4=np.flatnonzero(j==4);i6=np.flatnonzero(j==6);U=T[np.ix_(i6,i4)];shell=(0,3)
    withp=p[i6][:,shell].sum(1)>0
    def pure(raw,s):
        h=deg==s
        return C[:,h]@(L.T@raw)[h]
    def embed(d,pkey,raw):
        s=d-sum(pkey);z=np.zeros((j==d).sum());z[(p[j==d]==pkey).all(1)]=(L.T@raw)[deg==s]
        return z
    def bump(t,i,r):
        t=list(t);t[i]+=r;return tuple(t)
    def trial(pt,st):
        # h[0]=q3^3 * spectator, h[3]=-q0^3 * spectator, common exterior p-Hermite factor
        pd=sum(pt);s=6-pd;E=np.zeros(len(q)); gb={i:np.zeros(len(q)) for i in shell}
        v={}
        for i,l,sign in [(0,3,1),(3,0,-1)]:
            top=np.zeros(len(q));top[Q[bump(st,l,3)]]=sign;v[i]=pure(top,s-1)
            for k in range(4):gb[l][Q[bump(st,k,1)]]+=sign*kh[i,k]
            for z,t in enumerate(q):
                if deg[z]>s-1:continue
                cc=v[i][z]
                for k in range(4): E[Q[bump(t,k,1)]]+=K[i,k]*cc
                if deg[z]+3<=s:E[Q[bump(t,i,3)]]+=e*cc  # omitted top cancels between rows
                if t[i]:E[Q[bump(t,i,-1)]]-=t[i]*cc
        pureerr=np.linalg.norm(L.T@(E-pure(E,s)))
        if pureerr>2e-9:raise ValueError(pureerr)
        bare=np.zeros(len(q))
        for i in shell:
            for z in np.flatnonzero(deg==s-3):bare[Q[bump(q[z],i,3)]]+=gb[i][z]
        fix={i:g.copy() for i,g in gb.items()}
        for z in np.flatnonzero(deg==s):
            r=E[z]-bare[z]
            elig=[i for i in shell if q[z][i]>=3]
            if not elig:assert abs(r)<2e-12;continue
            for i in elig:fix[i][Q[bump(q[z],i,-3)]]+=r/len(elig)
        def src(g):
            return sum(embed(4,bump(pt,i,1),pure(g[i],s-3)) for i in shell)
        fy=src(fix);fh=src(gb);y=embed(6,pt,E)
        last=(U@fy)*(~withp)
        err=np.linalg.norm(last-e*y);assert err<4e-9
        def cn(raw):return float(np.linalg.norm(np.sqrt(pi.ravel())*(R@raw)))
        cond_true=cn(E);assert cond_true<4e-8
        return fy,fh,dict(momentum_degree=int(pd),position_spectator=list(map(int,st)),conditional_divergence=cond_true,
                          conditional_bare=cn(pure(bare,s)),true_grade_error=float(pureerr),
                          last_vertex_error=float(err),input_correction=float(np.linalg.norm(fy-fh)),
                          relative_correction=float(np.linalg.norm(fy-fh)/np.linalg.norm(fh)))
    # All ten symmetric tensors on the two exterior positions and two exterior momenta
    labels=[]
    ext=[(s,k) for s in range(2) for k in (1,2)]
    for h,(pa,ia) in enumerate(ext):
        for pb,ib in ext[h:]:
            pt=np.zeros(4,dtype=int);st=pt.copy();(pt if pa else st)[ia]+=1;(pt if pb else st)[ib]+=1
            labels.append((tuple(pt),tuple(st)))
    data=[trial(pt,st) for pt,st in labels]; A=np.stack([v[0] for v in data],axis=1);AH=np.stack([v[1] for v in data],axis=1)
    def compare(A):
        P,s,_=np.linalg.svd(A,full_matrices=False);assert s[-1]>1e-5
        W=(U@P)@P.T;Tf=T.copy();Tf[np.ix_(i6,i4)]-=W;Tf[np.ix_(i4,i6)]+=W.T
        ans=[]
        for z in (0.,.08):
            M=T+z*np.eye(len(b));S=Tf+z*np.eye(len(b));y=np.linalg.solve(S,b);x=np.linalg.solve(M.T,b)
            diff=b@(np.linalg.solve(M,b)-y);paid=x[i4]@W.T@y[i6]-x[i6]@W@y[i4]
            assert abs(diff-paid)<2e-12
            ans.append(dict(z=z,full_heat=float(.5-b@np.linalg.solve(M,b)),exchange_removed=float(.5-b@y),diff=float(diff),algebra_error=float(abs(diff-paid))))
        return dict(rank=len(s),smallest_input_singular_value=float(s[-1]),heat=ans)
    if return_matrices:
        return T,p,j,b,U,i4,i6,A,AH
    return dict(epsilon=e,nodes=nodes,all_spectators=[v[2] for v in data],corrected=compare(A),uncorrected=compare(AH))
if __name__=='__main__':print(json.dumps([run(.1,98),run(.24,100),run(.24,124)],indent=2))
