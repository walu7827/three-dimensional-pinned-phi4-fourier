"""Finite true-Gibbs Galerkin and direct comparison with a congruence.
The finite-dimensional gradient contains the gradients of all retained position polynomials."""
import json
import numpy as np
from check_cubic_exchange import run as exchange
from check_layer_momentum_return import model


def test(N,e,order,combined=False):
    if combined:
        T,p,j,b,U,i4,i6,X,_=exchange(e,order,return_matrices=True)
        hp=p[i6][:,[0,-1]].sum(1)>0
        target=(U@X)*(~hp[:,None])
        Q=np.linalg.qr(target,mode='reduced')[0]
        Y=U*hp[:,None]+Q@(Q.T@U)*(p[i4][:,[0,-1]].sum(1)==1)
        T[np.ix_(i6,i4)]-=Y;T[np.ix_(i4,i6)]+=Y.T;U=U-Y
    else:
        T,p,j,b=model(N,e,order);i4=np.flatnonzero(j==4);i6=np.flatnonzero(j==6);U=T[np.ix_(i6,i4)]
    ix=np.flatnonzero(p.sum(1)==0);G=T[:,ix]
    Q,RR=np.linalg.qr(G,mode='reduced')
    # A = B P (U-U*), with B the inverse of T on centered position potentials.
    C=np.zeros((len(ix),len(T)))
    C[:,i4]=np.linalg.solve(RR,Q[i6].T@U)
    C[:,i6]-=np.linalg.solve(RR,Q[i4].T@U.T)
    QJ=np.zeros_like(T); QJ[:,i4]=Q@(Q[i6].T@U);QJ[:,i6]-=Q@(Q[i4].T@U.T)
    S=T-QJ+QJ.T
    TV=T.copy();TV-=G@C
    bycong=TV-C.T@TV[ix]
    err=float(np.max(abs(S-bycong))); assert err<7e-12
    # Independently remove the complete pure-grade gradient subspaces, preserving all other blocks.
    pc={};ranks=[]
    for d,ii in [(4,i4),(6,i6)]:
        test_ix=ix[j[ix]<=d]
        forbidden=(j!=d)&(p.sum(1)==1)
        mat=T[np.ix_(np.flatnonzero(forbidden),test_ix)]
        _,sing,vh=np.linalg.svd(mat,full_matrices=True)
        null=vh[np.sum(sing>1e-9):].T
        grad=T[np.ix_(ii,test_ix)]@null
        u,s,_=np.linalg.svd(grad,full_matrices=False)
        pc[d]=u[:,s>1e-9]
        ranks.append(int((s>1e-9).sum()))
    left=U-pc[6]@(pc[6].T@U);reduced=left-(left@pc[4])@pc[4].T
    Sj=T.copy();Sj[np.ix_(i6,i4)]-=U-reduced;Sj[np.ix_(i4,i6)]+=(U-reduced).T
    rows=[]
    for z in (0.,.015,.12):
        def m(A):
            B=A.copy();B.flat[::len(B)+1]+=z;return float(b@np.linalg.solve(B,b))
        a=m(T);h=m(S);k=m(Sj)
        rows.append(dict(z=z,base_heat=.5-a,all_gradients_heat=.5-h,graded_heat=.5-k,difference=h-a))
        if z==0: assert max(abs(a-k),abs(a-h))<2e-11
    contour=[]
    if N==3:
        from check_first_covariance import expm
        V=np.eye(len(T));V[ix]-=C
        invV=np.linalg.inv(V); mass=invV.T@invV
        for z in (.03+.12j,.3+1.1j):
            r=b@np.linalg.solve(S+z*np.eye(len(b)),b);wz=b@np.linalg.solve(T+z*mass,b)
            assert abs(r-wz)<2e-11
            contour.append(dict(real=z.real,imag=z.imag,identity_error=float(abs(r-wz))))
        for t in (1.5,3.,12.):
            def triangle(D):
                v=np.linalg.solve(D,b);v1=np.linalg.solve(D,v-expm(-t*D)@v)
                return .5-float(b@(v-v1/t))
            contour.append(dict(t=t,base=triangle(T),cut=triangle(S)))
    # Genuine emitted packet and two short-age derivatives, as seen by the unmodified graded T.
    a1=p[i6].sum(1)==2; w=T[i4]@b; A4=T[np.ix_(i4,i4)]
    def arm(h):
        z=np.zeros(len(T));z[i4]=h;z-=Q@(Q.T@z);v=np.zeros(len(T));v[i6]=U@z[i4]
        return v-Q@(Q.T@v)
    vals=[arm(v) for v in (w,-A4@w,(A4@A4)@w)]
    return dict(layers=N,epsilon=e,nodes=order,combined=combined,dimension=len(b),position_rank=len(ix),
        graded_gradient_ranks=ranks,congruence_error=err,removed_fraction=float(np.linalg.norm(U-reduced)/np.linalg.norm(U)),
        rows=rows,contour_and_triangle=contour,packet_norm=[float(np.linalg.norm(v)) for v in vals],
        packet_two_momentum=[float(np.linalg.norm(v[i6][a1])) for v in vals])
if __name__=='__main__':print(json.dumps([test(3,.04,92),test(3,.12,102),test(4,.24,116),test(4,.24,116,True)],indent=2))
