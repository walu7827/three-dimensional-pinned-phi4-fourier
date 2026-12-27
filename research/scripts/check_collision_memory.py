"""R117. Signed heat-to-heat paths of the actual degree-changing vertices.
Each exponential segment is normalized; each splice costs 1/alpha.
Count returns by independent subset propagation and by full enumeration.
These finite resolvents diagnose the sectors; the theorem uses a sharp triangle.
"""
import json,itertools
import numpy as np
from check_shared_wave_returns import board

def examine(out,rr,gener,charges,labels,alpha,initial_error):
    k,d=len(labels),len(charges[0]);q=np.asarray(charges)
    rr=np.array(rr);start=np.einsum('kij,kj->ki',rr,q)
    step=np.einsum('hij,hjkb->hikb',rr,out)/alpha**2
    whole=start.copy();paths={(1<<i,i):start[i] for i in range(k)}
    returned=np.zeros_like(start);rows=[];err=initial_error
    for num in range(1,8):
        new={};rnext=np.einsum('hikb,kb->hi',step,returned)
        for (mask,last),v in paths.items():
            for h in range(k):
                a=step[h,:,last,:]@v
                if h!=last and mask&(1<<h):rnext[h]+=a
                else:
                    key=(mask|(1<<h),h)
                    new[key]=new.get(key,0)+a
        paths=new;returned=rnext
        whole=np.einsum('hikb,kb->hi',step,whole)
        fresh=np.zeros_like(start)
        for (_,h),v in paths.items():fresh[h]+=v
        scale=max(1.e-20,np.linalg.norm(whole),np.linalg.norm(fresh),np.linalg.norm(returned))
        err=max(err,np.linalg.norm(whole-fresh-returned)/scale)
        if num<=3:
            direct=np.zeros((2,k,d))
            for seq in itertools.product(range(k),repeat=num+1):
                runs=[s for s,_ in itertools.groupby(seq)]
                isreturn=len(set(runs))!=len(runs);v=start[seq[0]]
                for b,h in zip(seq,seq[1:]):v=step[h,:,b,:]@v
                direct[int(isreturn),seq[-1]]+=v
            err=max(err,np.linalg.norm(direct-np.array([fresh,returned]))/scale)
        rows.append(dict(intervals=num,all=float(np.sum(q*whole)),without_return=float(np.sum(q*fresh)),
                         with_return=float(np.sum(q*returned))))
    assert err<3e-11,err
    return dict(labels=list(map(int,labels)),alpha=alpha,max_relative_path_error=float(err),signed_rows=rows)
def colors():
    # Exhaust the random colors and project actual noncommuting axial matrices.
    rng=np.random.default_rng(117);k=4;d=2;r=3;A,B=rng.normal(size=(2,k*d,k*d));Z=np.arange(k*d)//d
    A[Z[:,None]==Z]=0;B[Z[:,None]==Z]=0
    exact=A@B;exact[Z[:,None]==Z]=0
    masked=np.zeros_like(exact)
    for chi in itertools.product(range(r),repeat=k):
        c=np.array(chi)[Z]
        for bits in range(1,1<<r):
            v=((bits>>c)&1)
            masked+=(-1)**(r-bits.bit_count())*(v[:,None]*A)@(v[:,None]*B*v)
    import math
    masked*=r**r/(r**k*math.factorial(r))
    err=float(np.max(abs(exact-masked)));assert err<2e-13
    return err
if __name__=='__main__':
    print(json.dumps(dict(color_error=colors(),boards=[dict(n=n,M=m,**board(n,m,rate,analyze=examine))
                    for n,m,rate in [(1,2,1.),(1,3,1.5),(2,3,1.)]]),indent=2))
