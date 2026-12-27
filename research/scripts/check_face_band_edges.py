"""Finite Hartree board, periodic reference and exact equal-mass label counts."""
from collections import Counter
from functools import lru_cache
import json
import numpy as np


def div(a,b):
    a=list(a);c=[0]*(len(a)-len(b)+1)
    for j in reversed(range(len(c))):
        c[j]=a[j+len(b)-1]
        for k,x in enumerate(b):a[j+k]-=c[j]*x
    assert not any(a)
    return c


@lru_cache(None)
def cyclo(m):
    a=[-1]+[0]*(m-1)+[1]
    for d in range(1,m):
        if m%d==0:a=div(a,cyclo(d))
    return a


def mass_groups(m):
    poly=cyclo(m);rank=len(poly)-1;b=np.zeros(rank,dtype=int);b[0]=1
    roots=[]
    for j in range(m):
        roots.append(b.copy())
        b=np.r_[0,b[:-1]]-b[-1]*np.array(poly[:-1])
    assert np.array_equal(b,roots[0])
    cos=[roots[j]+roots[-j%m] for j in range(m)]
    return [tuple(x+y) for x in cos for y in cos]


def counts(m):
    keys=mass_groups(m);groups=Counter(keys)
    exceptional=groups.pop((0,)*len(keys[0]),0)
    assert exceptional==(2*m-2 if m%2==0 else 0)
    return dict(M=m,nonzero_max=max(groups.values()),exceptional=exceptional,
                equal_ordered_pairs=exceptional**2+sum(c*c for c in groups.values()))


def board(n,m):
    N=n+1;e=n**-.5;I=np.eye(N);F=I[:,[0,-1]];Hf=F@F.T
    L=np.diff(I,axis=0).T@np.diff(I,axis=0)
    d=2*np.pi*np.arange(m)/m
    masses,w=np.unique(np.round(5-2*np.cos(d[:,None])-2*np.cos(d),12),return_counts=True)
    w=w/(m*m);lam=2-2*np.cos(2*np.pi*np.arange(N)/N)
    c=np.full(N,.15);b=.15
    for _ in range(100):
        nf=sum(a*np.linalg.inv(L+mu*I+np.diag(3*e*c)).diagonal() for a,mu in zip(w,masses))
        nb=np.sum(w[:,None]/(masses[:,None]+3*e*b+lam[None,:]))/N
        if max(np.max(abs(nf-c)),abs(nb-b))<1e-13:break
        c=(nf+c)/2;b=(nb+b)/2
    flat=sum(a*np.linalg.inv(L+(mu+3*e*b)*I).diagonal() for a,mu in zip(w,masses))
    assert min(flat-b)>-1e-12
    scales=sorted({1/N,2/N,1/np.sqrt(N),.33,.5})
    peak=np.zeros(len(scales));diag=peak.copy();rankmax=peak.copy()
    for mu in masses:
        base=mu+3*e*b;K=L+mu*I+np.diag(3*e*c)
        vals,V=np.linalg.eigh(K)
        freq=np.r_[np.sqrt(vals),np.linspace(.4,4,45),
                   np.sqrt(np.maximum(0,np.r_[base-np.array(scales)**2,base+4+np.array(scales)**2]))]
        masks=[(vals>=base+2*a*a)&(vals<=base+4-2*a*a) for a in scales]
        for j,(a,G) in enumerate(zip(scales,masks)):
            diag[j]=max(diag[j],np.sum(V[:,~G]**2,axis=1).max()/a)
            rankmax[j]=max(rankmax[j],np.sum(~G)/(N*a))
        for k in freq:
            y=V.T@np.linalg.solve(K-k*k*I+1j*k*Hf,F)
            for j,(a,G) in enumerate(zip(scales,masks)):
                if G.any():peak[j]=max(peak[j],(1+k*k)*np.linalg.norm(y[G],2)**2*a*a/N)
    return dict(n=n,M=m,epsilon=e,min_bare_free_minus_ring=float(np.min(flat-b)),
                min_true_layer_shift=float(np.min(3*e*(c-b))),scales=scales,
                max_bad_diagonal_over_a=diag.tolist(),max_bad_rank_over_Na=rankmax.tolist(),
                sampled_good_density_times_a2_over_N=peak.tolist())


if __name__=='__main__':
    print(json.dumps(dict(boards=[board(*s) for s in [(8,4),(16,8),(31,9),(48,12)]],
                          labels=[counts(m) for m in [8,12,17,24,30,47,60,96,120]]),indent=2))
