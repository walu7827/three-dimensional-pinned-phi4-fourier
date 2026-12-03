"""R106. Deterministic linear reference and counting tests only."""
import json
import numpy as np


def calc(n):
    N=n+1;m=n
    freq=2*np.pi*np.arange(m)/m
    kxy=(7-2*np.cos(freq[:,None])-2*np.cos(freq)).ravel();eps=n**-.5
    c=np.zeros(N)+.2
    def diagvals(c):
        a=kxy[:,None]+3*eps*c[None,:];a[:,[0,-1]]-=1
        l=np.zeros_like(a);r=np.zeros_like(a)
        for j in range(1,N):l[:,j]=1/(a[:,j-1]-l[:,j-1])
        for j in range(N-2,-1,-1):r[:,j]=1/(a[:,j+1]-r[:,j+1])
        return np.mean(1/(a-l-r),axis=0)
    for j in range(140):
        new=diagvals(c)
        if max(abs(new-c))<3e-14:break
        c=(new+c)/2
    else:raise ValueError('fixed point')
    vals=[]
    for k in ((0,0),(m//4,m//3),(m//2,m//2)):
        s=kxy[k[0]*m+k[1]]+3*eps*c
        s[[0,-1]]-=1;K=np.diag(s)-np.diag(np.ones(N-1),1)-np.diag(np.ones(N-1),-1)
        G=np.zeros((N,N));G[0,0]=G[-1,-1]=1
        A=np.block([[np.zeros_like(K),np.eye(N)],[-K,-G]])
        eig=np.linalg.eigvals(A);slow=eig[np.argmax(eig.real)]
        val=np.linalg.svd(1j*slow.imag*np.eye(2*N)-A,compute_uv=False)[-1]
        vals.append(dict(k=list(k),gap_times_N3=float(-slow.real*N**3),resolvent_at_slow_frequency_over_N3=float(1/val/N**3)))
    j=np.arange(N);ev=-2*np.cos(j*np.pi/N)
    allowed=(j[:,None]<j)&((j[:,None]+j)%2==1)
    mask=abs(ev[:,None]-ev[None,:])<=eps
    return dict(n=n,M=m,hartree_defect=float(abs(c-diagvals(c)).max()),
                axial_opposite_parity_pairs=int(allowed.sum()),inside_epsilon_band=int((allowed&mask).sum()),samples=vals)


if __name__=='__main__':
    print(json.dumps([calc(n) for n in (8,16,32,64)],indent=2))
