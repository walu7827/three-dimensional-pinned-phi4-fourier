"""R108. Integrate the complete positive open-slab spectral measure over both narrow bands."""
import json
import numpy as np


def frame(n):
    N=n+1;M=n;eps=n**-.5
    f=4*np.sin(np.pi*np.arange(M)/M)**2
    dxy=(f[:,None]+f[None,:]).ravel()
    free=3+dxy[:,None]
    ring=1+dxy[:,None]+4*np.sin(np.arange(N)*np.pi/N)**2
    cm=.2;c=np.full(N,cm)
    for it in range(180):
        cm=(cm+(1/(ring+3*eps*cm)).mean())/2
        a=free+3*eps*c[None,:];a[:,[0,-1]]-=1
        l=np.zeros_like(a);r=l.copy()
        for i in range(1,N):l[:,i]=1/(a[:,i-1]-l[:,i-1])
        for i in range(N-2,-1,-1):r[:,i]=1/(a[:,i+1]-r[:,i+1])
        new=(1/(a-l-r)).mean(axis=0)
        c=(c+new)/2
    k=(M//4,M//3);delta=f[k[0]]+f[k[1]]
    diag=3+delta+3*eps*c;diag[[0,-1]]-=1
    K=np.diag(diag)-np.diag(np.ones(N-1),1)-np.diag(np.ones(N-1),-1)
    damp=np.zeros((N,N));damp[0,0]=damp[-1,-1]=1
    A=np.block([[np.zeros_like(K),np.eye(N)],[-K,-damp]])
    cov=np.block([[np.linalg.inv(K),np.zeros_like(K)],[np.zeros_like(K),np.eye(N)]])
    eig,B=np.linalg.eig(A);Bi=np.linalg.inv(B);worst=0.;psd=0.;condition=np.linalg.cond(B)
    def spectral(lo,hi):
        coeff=-1j*(np.log(1j*hi-eig)-np.log(1j*lo-eig))
        Y=(B*coeff)@Bi@cov
        return (Y+Y.conj().T)/(2*np.pi)
    def direct(lo,hi,points):
        u,w=np.polynomial.legendre.leggauss(points);tot=np.zeros_like(A,dtype=complex)
        for o,wt in zip((hi+lo+(hi-lo)*u)/2,w):
            G=np.linalg.solve(1j*o*np.eye(2*N)-A,np.eye(2*N)[:,[N,2*N-1]])
            tot+=wt*G@G.conj().T
        return (hi-lo)*tot/(2*np.pi)
    S=slice(0,N);P=slice(N,None)
    def maxnorm(Q,J):
        lam,U=np.linalg.eigh(Q);Qh=(U*np.sqrt(np.maximum(lam,0)))@U.conj().T
        return float(np.sqrt(max(0,np.linalg.eigvalsh(Qh@J@Qh)[-1])))
    rows=[]
    for edge in (0,1):
        om=np.sqrt(1+delta+3*eps*cm+4*edge)
        for width in (.04,.01,.0025):
            G=spectral(om-width,om+width);F=spectral(-om-width,-om+width)
            psd=min(psd,float(np.linalg.eigvalsh(G)[0]),float(np.linalg.eigvalsh(F)[0]))
            G0=G[S,S];F0=F[S,S];QQ=G0*F0
            W=G[P,P]*F0+G0*F[P,P]+G[S,P]*F[P,S]+G[P,S]*F[S,P]
            zero=maxnorm(QQ,QQ);physical=maxnorm(QQ,W)
            diff=np.diff(np.eye(N),axis=0) if edge==0 else np.eye(N)[:-1]+np.eye(N)[1:]
            if n==8:
                test=direct(om-width,om+width,128)
                worst=max(worst,float(np.max(abs(test-G))))
            assert physical<=2*width*zero+1e-10
            rows.append(dict(edge=edge,width=width,max_layer_mass=float(G0.diagonal().real.max()),
               max_bond_difference_mass=float((diff@G0@diff.T).diagonal().real.max()),
               axial_pair_norm=zero,axial_force_pair_norm=physical))
    assert psd>-1e-10 and worst<5e-8
    return dict(n=n,M=M,k=k,max_eigenvector_condition=float(condition),positive_matrix_min=psd,
                quadrature_crosscheck=worst if n==8 else None,rows=rows)


if __name__=='__main__':
    print(json.dumps([frame(n) for n in (8,16,32,64)],indent=2))
