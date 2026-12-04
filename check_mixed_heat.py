"""Independently assemble all remaining low-to-high vertices on the original
Gibbs polynomial Galerkin matrix. No unknown heat inverse enters the construction."""
import json
import numpy as np
from check_diagonal_heat import run as basis
from check_first_covariance import expm
def run(N,e,nodes,deg,depth=0):
    T,p,j,b,Sigma,h,I,embed=basis(N,e,nodes,deg,basis_only=True)
    n=len(b);Id=np.eye(n); ind=range(N);G=np.linalg.inv(Sigma);shell=np.minimum(np.arange(N),np.arange(N)[::-1])<=depth
    bath=np.array([i in [0,N-1] for i in ind]);D=np.diag(p[:,bath].sum(1))
    def skew(a):return a-a.T
    def dual(a):return np.linalg.solve(a.T@a,a.T)
    def mx(a):return 0. if not a.size else float(np.max(abs(a)))
    def c(a):return np.column_stack(a)
    zero=I[0]*0
    cross=c([embed([(I[k],1)],I[i]) for i in ind for k in ind])
    M=dual(cross);pw=p.sum(1); high=(j>2)[:,None]
    kin=[];pot=[];low=[];xi=[[(3*I[i],1)]+[(I[k],-h[i,k]) for k in ind] for i in ind]
    for i in ind:
        for k in range(i,N):
            if not(shell[i] or shell[k]):continue
            kin.append(embed([(zero,1)],I[i]+I[k])); z=0*b
            if shell[i] and shell[k]:pot.append(z);low.append(z);continue
            a,l=(i,k) if shell[i] else (k,i)
            pot.append(embed([(I[l]+3*I[a],-e),(I[l]+I[a],e*h[a,a])],zero))
            low.append(embed([(I[t],-e*h[a,t]) for t in ind if t!=a],I[l]))
    pk=c(kin);K=c(pot)@pk.T;W=high*(T@pk);Elow=c(low)
    Ef=W-T@c(pot)-Elow
    assert mx(Ef[p[:,shell].sum(1)==0])<1e-9
    B0=T-skew(W@pk.T)+skew(Elow@pk.T)
    Z=c([embed([(s,v*e*Sigma[k,l]) for l in ind for s,v in xi[l]],I[i]) for i in ind for k in ind])
    H=Z@M;V1=Id-K;V2=Id+H
    ham=V2.T@(B0-D)@V2;B1=ham+D
    grad=[];primitive=[];rot=[];stress=[];touched=[]
    for i in ind:
        for k in range(i,N):
            grad.append(cross[:,i*N+k]+cross[:,k*N+i])
            primitive.append(embed([(I[i]+I[k],-1)],zero))
            if k==i:continue
            om=np.zeros((N,N));om[i,k]=1;om[k,i]=-1
            rot.append(cross@(om@G).ravel())
            stress.append(embed([(2*I[k],-3*e),(2*I[i],3*e),(zero,3*e*(Sigma[k,k]-Sigma[i,i]))],I[i]+I[k]))
            touched.append(shell[i] or shell[k])
    grad=c(grad);rot=c(rot);st=c(stress)
    dg=dual(grad);dr=dual(rot)
    assert mx(grad.T@rot)<1e-9
    Ug=(high*(ham@grad))@dg
    Kg=c(primitive)@dg@Ug.T;V3=Id+Kg
    B2=B1-skew(Ug)
    assert mx(V3.T@B1@V3-B2)<5e-9
    Wrot=(st*np.array(touched))@dr;S=B2-skew(Wrot)
    untouched=(~np.array(touched))
    # Check all mixed inputs, not only the exterior pair subspace.
    mixed_error=mx(high*(S@cross)-(st*untouched)@(dr@cross))
    assert mixed_error<3e-9 and mx(high*(S@pk))<3e-9
    V=V1@V2@V3;true=V.T@T@V
    error=V2.T@skew(Ef@pk.T)@V2+V2.T@D@V2-D+skew(Wrot)
    split=mx(true-S-error);assert split<3e-9
    lowall=np.flatnonzero(j==2); hi=np.flatnonzero(j>2)
    U=S[np.ix_(hi,lowall)];U0=T[np.ix_(hi,lowall)]
    def heat(A,z):
        return .5-(b@np.linalg.solve(A+z*Id,b))
    rows=[dict(width=z,physical=float(heat(T,z)),congruent=float(heat(true,z)),reduced=float(heat(S,z))) for z in (0.,.12)]
    assert abs(rows[0]['physical']-rows[0]['congruent'])<1e-10
    for z in [.13,.08+.27j]:
        err=abs(b@np.linalg.solve(true+z*(V.T@V),b)-b@np.linalg.solve(T+z*Id,b))
        assert err<1e-10
    if N==3 and deg==4:
        for t in [1.,4.,15.]:
            def jheat(A):
                y=np.linalg.solve(A,b);return .5-b@(y-np.linalg.solve(A,y-expm(-t*A)@y)/t)
            rows.append(dict(t=t,physical=float(jheat(T)),reduced=float(jheat(S))))
    return dict(layers=N,degree=deg,nodes=nodes,depth=depth,epsilon=e,dimension=n,
        low_high_before=float(np.linalg.norm(U0)),low_high_after=float(np.linalg.norm(U)),
        mixed_error=mixed_error,congruence_split_error=split,mixed_pos_fourth_after=mx((S@cross)[(pw==0)&(j==4)]),
        mixed_face_or_shell_pairs=int(sum(touched)),remaining_mixed_pairs=int(sum(untouched)),rows=rows)
if __name__=='__main__':print(json.dumps([run(*s) for s in [(3,.05,92,4),(3,.15,102,6),(4,.12,102,4),(5,.12,104,4,1)]],indent=2))
