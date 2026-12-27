"""R118. Physical 2->4->6->4->2 heat insertion on a finite slab.
Separate the Wick pairings exchanging all three local legs and classify
the two spectator triples by their transverse orbits. No sampling."""
import json,itertools,math
import numpy as np
from check_section_response import layer
from check_first_covariance import expm

def run(n,m,stretch):
    _,eps,_,H=layer(n,m);v=len(H);d=m*m;I=np.eye(v);z=0*I
    lam,U=np.linalg.eigh(H);S=np.block([[(U*lam**-.5)@U.T,z],[z,I]])
    sg=np.r_[np.ones(d),np.zeros((n-1)*d),-np.ones(d)]
    A=np.linalg.solve(S,np.block([[z,I],[-H,-np.diag(abs(sg))]])@S)
    q,p=S[:,:v],S[:,v:];B=np.diag(np.r_[np.zeros(v),np.sqrt(n)*sg/(2*m)])
    times=np.array([.23,.41,.57,.35,.29])*n*stretch
    L=expm(times[0]*A);R=expm(times[4]*A.T)
    left=L@B@L.T;right=R@B@R.T
    la=expm(times[1]*A);rb=expm(times[3]*A.T);M=expm(times[2]*A.T)
    def four(cols):
        x=np.einsum('ia,ja,ka,la->ijkl',*cols,optimize=True)
        return sum(x.transpose(t) for t in itertools.permutations(range(4)))/24
    g=-6*eps*four([la@q,la@q,la@p,la@left@q])
    f=-2*eps*four([rb@q,rb@q,rb@q,rb@right@p])
    gx=np.tensordot(q.T,g,axes=1);fx=np.tensordot(p.T,f,axes=1)
    def read(x,a,b,c):
        cols=np.einsum('ia,ja,ka->ijka',a,b,c,optimize=True)
        return x.reshape(v,-1)@cols.reshape(-1,v)
    bq=M@q;aq=M.T@q;ap=M.T@p
    ll=read(gx,bq,bq,bq);rr=read(fx,aq,aq,ap)
    scale=36*48*eps**2;whole=scale*np.sum(ll*rr.T)
    F=np.fft.fft2(np.eye(d).reshape(m,m,d),axes=(0,1),norm='ortho').reshape(d,d)
    k=np.arange(d);orb=np.minimum(k,((-(k//m))%m)*m+(-k%m))
    P=[np.kron(np.eye(2*(n+1)),(F[orb==x].conj().T@F[orb==x]).real) for x in sorted(set(orb))]
    bl=[u@bq for u in P];al=[u@aq for u in P];pl=[u@ap for u in P]
    lc={};rc={}
    for a,b,c in itertools.combinations_with_replacement(range(len(P)),3):
        mask=frozenset((a,b,c));per=set(itertools.permutations((a,b,c)))
        lc[mask]=lc.get(mask,0)+len(per)*read(gx,bl[a],bl[b],bl[c])
        r0=0.
        for h in sorted(mask):
            i,j=next((i,j) for i,j,k in per if k==h)
            r0+=sum(k==h for _,_,k in per)*read(fx,al[i],al[j],pl[h])
        rc[mask]=rc.get(mask,0)+r0
    reuse=fresh=0.
    for a,x in lc.items():
        for b,y in rc.items():
            w=scale*np.sum(x*y.T)
            if a&b:reuse+=w
            else:fresh+=w
    gap=max(abs(whole-reuse-fresh),np.max(abs(sum(lc.values())-ll)),np.max(abs(sum(rc.values())-rr)))
    groups=None
    if m==1:
        # Independent six-slot inner product; classify all 720 permutations.
        pre=np.einsum('ai,bi,ci,ijkl->abcjkl',q,q,p,gx,optimize=True)
        post=np.einsum('ai,bi,ci,ijkl->abcjkl',q,q,q,fx,optimize=True)
        for j in range(6):post=np.moveaxis(np.tensordot(M,post,axes=(1,j)),0,j)
        groups=np.zeros(4)
        for perm in itertools.permutations(range(6)):
            nu=sum(h<3 for h in perm[:3]);groups[nu]+=48*eps**2*np.vdot(pre,post.transpose(perm))
        gap=max(gap,abs(groups[0]-whole))
    assert gap<3e-11,(n,m,gap)
    return dict(n=n,M=m,epsilon=eps,physical_durations=times.tolist(),zero_local=float(whole),
                spectator_triples_overlap=float(reuse),disjoint=float(fresh),
                by_number_of_local_pairs=None if groups is None else groups.tolist(),max_error=float(gap))
if __name__=='__main__':print(json.dumps([run(n,m,t) for n,m,t in [(1,1,1.),(1,2,1.),(2,2,1.4),(1,3,.8)]],indent=2))
