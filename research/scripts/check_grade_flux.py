"""Small Gibbs Galerkin algebra for (714), (719), (735)-(739), (743)-(745).

No space or time scaling fit. Use the unconditioned w as z (empty face strip)
to check both parity slots. The proof of conditional elimination is separate.
Run with OPENBLAS_NUM_THREADS=1. Requires NumPy.
"""
import json
import numpy as np
from check_return_flux import slab_matrices
from grade_hermite import assemble
from check_crossing_tail import exponential

C=.27
DELTA=.09


def sample(N,top,order):
    T,b,th,Ke,j=slab_matrices(N,top,order,assemble=assemble)
    K=(N-1)*T
    B=np.sqrt(N-1)*b
    D=(K+K.T)/2
    eye=np.eye(len(B))
    solve=np.linalg.solve
    u=solve(K,B)
    G=.5-B@u
    base=[np.linalg.norm(K.T-th[:,None]*K*th[None,:],ord=np.inf),
          np.linalg.norm(D*(j[:,None]!=j[None,:]),ord=np.inf)]
    flows=[]
    for s in (0.,.002,.1):
        x=solve(K+s*eye,B)
        for J in range(2,top,2):
            lo,hi=j==J,j==J+2
            cross=-x[hi]@K[np.ix_(hi,lo)]@x[lo]
            tail=x*(j>J)
            power=tail@(D+s*eye)@tail
            base.append(abs(cross-power))
            flows.append(dict(s=s,J=J,net=float(cross),tail=float(power)))
    assert max(base)<1.e-10
    # Time integrals by the semigroup identities. Separately evaluate the
    # half-time pairing by Gauss-Legendre quadrature using eigendecomposition.
    ev,U=np.linalg.eig(K)
    assert ev.real.min()>0
    pts,weights=np.polynomial.legendre.leggauss(72)
    def readouts(d):
        k=int((j==2).sum())
        m=(j>=4)&(j<=d-2)
        a=np.exp(C*j/2)
        E=K[:,:k].copy()
        E[:k]-=Ke
        # Stack both slots of (714); rows above d vanish analytically.
        A=np.vstack([a[:,None]*K[:,m],DELTA*np.diag(a[m])])
        rhs=np.vstack([-a[:,None]*E,np.zeros((m.sum(),k))])
        corr=np.linalg.lstsq(A,rhs,rcond=None)[0] if m.any() else np.empty((0,k))
        defect=E+K[:,m]@corr
        p=np.zeros_like(B)
        p[:k]=solve(Ke+defect[:k],B[:k])
        p[m]=corr@p[:k]
        z=defect@p[:k]
        z[:k]=0
        z[j>d]=0
        g=.5-B@p
        v=solve(K,z)
        rev=solve(K.T,z)
        M=z@v
        err=[np.linalg.norm(K@p-B-z),
             np.linalg.norm(A.T@(A@corr-rhs))/(1+np.linalg.norm(A)),
             abs(M-v@D@v),abs(M-rev@D@rev),
             abs(G-g-(th*p)@z+(th*z)@v)]
        assert M>0
        ranks=[]
        for t in (1/DELTA,1/M,4/M):
            Kt=K+t*np.outer(z,z)
            y=solve(Kt,B)
            vt=solve(Kt,z)
            back=solve(Kt.T,z)
            Gt=.5-B@y
            deficit=1-t*z@vt
            L=(B@vt)/np.sqrt(vt@D@vt)
            H=(B@back)/np.sqrt(back@D@back)
            err.extend([abs(G-Gt+(1-deficit)*L*H),
                        abs(deficit-1/(1+t*M)),
                        abs(vt@D@vt-deficit*(z@vt)),
                        abs(np.sqrt(M)*H+M-z@p)])
            ranks.append(dict(t=float(t),G=float(Gt),deficit=float(deficit),
                              forward=float(L),backward=float(H)))
        for t in (.07,1.2,4.):
            P=exponential(-t*K)
            J=solve(K,eye-P)
            tri=solve(K,eye-J/t)
            actual=B@tri@B
            Z=U@(np.exp(-ev[:,None]*(pts+1)*t/4)*solve(U,z)[:,None])
            half=t/4*np.sum(weights*(1-pts)*np.sum(th[:,None]*Z*Z,axis=0))
            predicted=B@p-B@J@p/t-(th*p)@z+(th*p)@J@z/t+half
            err.extend([abs(actual-predicted),abs(half-(th*z)@tri@z)])
            # (745) on [0,t]. Directly integrate actual inter-grade transfers.
            Y=U@(np.exp(-ev[:,None]*(pts+1)*t/2)*solve(U,z)[:,None])
            for l in range(2,top,2):
                lo,hi=j==l,j==l+2
                tail=Y*(j>l)[:,None]
                flux=-np.sum(Y[hi]*(K[np.ix_(hi,lo)]@Y[lo]),axis=0)
                power=np.sum(tail*(D@tail),axis=0)
                end=(np.linalg.norm((P@z)[j>l])**2-np.linalg.norm(z[j>l])**2)/2
                err.append(abs(t/2*(weights@(flux-power))-end))
        assert max(err)<1.e-11
        return dict(d=d,g=float(g),source_norm=float(np.linalg.norm(z)),
                    even_norm=float(np.linalg.norm(z[th==1])),
                    odd_norm=float(np.linalg.norm(z[th==-1])),
                    M=float(M),ranks=ranks,max_error=float(max(err)))
    return dict(N=N,top=top,order=order,G=float(G),flows=flows,
                base_error=float(max(base)),rows=[readouts(d) for d in range(4,top+1,2)])


if __name__=='__main__':
    print(json.dumps(dict(c=C,delta=DELTA,eps=.2,M_transverse=1,
        cases=[sample(n,j,o) for n,j in ((2,10),(3,6)) for o in (96,128)]),indent=2))
