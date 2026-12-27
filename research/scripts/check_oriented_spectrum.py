"""R112. Finite polynomial Galerkin check and a solvable unitary rotation control."""
import json
import numpy as np
from check_zero_width import gibbs_matrix
from check_short_returns import split
from check_residence_filter import expm

def run(N,order):
    *_,basis,k,gram,raw,_,mat=gibbs_matrix(order,N,.2)
    L=np.linalg.inv(np.linalg.cholesky(gram));T=L@raw@L.T;I=np.eye(len(T))
    theta=np.array([(-1.)**sum(t>=N for t in b[0][1]) for b in basis])
    bath=(L@mat(basis,[[(.5,(N,N)),(-.5,(2*N-1,2*N-1))]]))[:,0]
    lo=I[:,:k];hi=I[:,k:k+(len(T)-k)//5];solve=np.linalg.solve
    x=lo@solve(T[:k,:k],bath[:k]);D=hi-lo@solve(T[:k,:k],T[:k]@hi)
    trial=x+D@np.linalg.lstsq(np.vstack(((T@D)[k:],.12*np.eye(D.shape[1]))),
                               np.r_[(bath-T@x)[k:],np.zeros(D.shape[1])],rcond=None)[0]
    r=T@trial-bath
    gap=bath@(trial-solve(T,bath))
    assert abs(gap-((theta*trial)@r-(theta*r)@solve(T,r)))<1.e-11
    B=[];par=[]
    for p in [1,-1]:
        ids=[i for i,b in enumerate(basis) if theta[i]==p and all(N not in ix and 2*N-1 not in ix for _,ix in b)]
        h,_=split(solve(L.T,I[:,ids]));B.append(h);par.extend([p]*h.shape[1])
    op=np.column_stack(B);par=np.array(par);ii=np.eye(len(par));s=N-1
    v=np.sqrt(s)*op.T@r;pos=par==1;neg=~pos;rows=[]
    for l in [s/2,s,2*s]:
        p=expm(-l*T);ave=solve(T,p-p@p)/l
        # Independent Gauss-Legendre integration of the forward semigroup, via a
        # single eigendecomposition checked against scaling and squaring.
        eig,E=np.linalg.eig(T);inv=np.linalg.inv(E);gx,gw=np.polynomial.legendre.leggauss(32)
        avg=E@np.diag((gw/2)@np.exp(-(1.5+.5*gx[:,None])*l*eig))@inv
        qerr=np.linalg.norm(avg-ave,ord=2)
        U=(I+ave)/2;A=op.T@U@op;W=(A+A.T)/2;b=(A-A.T)/2
        for cut in [0.,.03]:
            la=1. if not cut else 1/(.5+.5*np.exp(cut)*np.expm1(cut)/cut)
            F=ii-la*A;M=ii-la*W;vals,Q=np.linalg.eigh(M);m=(Q/np.sqrt(vals))@Q.T
            sh=la*m@b@m;h=m@v;R=ii-sh@sh
            vp,vm=h*pos,h*neg
            vp2=vp@solve(R,vp);vm2=vm@solve(R,vm)
            cross=(par*h)@sh@solve(R,h)
            direct=(par*v)@solve(F,v)
            J=F*par;revers=np.linalg.norm(J-J.T,ord=2)
            t,V=np.linalg.eigh(J);amps=(V.T@v)**2
            spec=amps/t;calc=vp2-vm2+cross
            # Generalized Rayleigh optimum by independent parity-block solves.
            e=M+la**2*b.T@solve(M,b)
            verr=max(abs(vv-v[ix]@solve(e[np.ix_(ix,ix)],v[ix])) for ix,vv in [(pos,vp2),(neg,vm2)])
            err=max(abs(calc-direct),abs(sum(spec)-direct),verr,revers,qerr)
            assert err<5.e-9,(N,order,l,cut,err)
            assert abs(cross)<=2*min(np.linalg.norm(vp)*np.sqrt(vm2),np.linalg.norm(vm)*np.sqrt(vp2))+1.e-12
            rows.append(dict(l=l,tilt_times_l=cut,directed=direct,even=vp2,odd=vm2,cross=cross,
                             positive_inverse_mass=spec[t>0].sum(),negative_inverse_mass=-spec[t<0].sum(),
                             error=err,segment_quadrature_error=qerr))
    return dict(N=N,M=1,epsilon=.2,order=order,dc_trial_difference=gap,rows=rows)

def rotation(th):
    # Exact averaging of a Hamiltonian rotation with random duration in [1,2].
    a=(1+np.exp(1.5j*th)*np.sinc(th/(2*np.pi)))/2
    F=np.array([[1-a.real,a.imag],[-a.imag,1-a.real]])
    v=np.array([th,th/2]);t=np.array([1.,-1.]);h=v@v/(1-a.real)
    direct=float((t*v)@np.linalg.solve(F,v))
    return dict(theta=th,reversible_inverse=h,oriented_inverse=direct)

if __name__=='__main__':
    print(json.dumps(dict(plates=[run(N,o) for N in [4,5] for o in [96,128]],
                          rotations=[rotation(.2/2**i) for i in range(6)]),indent=2))
