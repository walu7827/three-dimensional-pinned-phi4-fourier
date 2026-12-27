"""Fock coefficient norms use monomials x^alpha/sqrt(alpha!). All-site quartic force."""
import math,itertools,json
import numpy as np
from check_tensor_stress import basis

def run(d):
    b={j:basis(d,j) for j in (2,4,5)};idx={j:{x:i for i,x in enumerate(b[j])} for j in b}
    edges=list(itertools.combinations(range(d),2));cols=[]
    for (i,j),(k,l) in itertools.combinations_with_replacement(edges,2):
        A=np.zeros((d,d,len(b[2])))
        for x,z,e in [(i,j,1),(j,i,-1)]:
            for y,t,f in [(k,l,1),(l,k,-1)]:
                al=tuple(int(s==x)+int(s==y) for s in range(d))
                A[z,t,idx[2][al]]+=e*f*math.sqrt(1+(x==y))/2
                A[t,z,idx[2][al]]+=e*f*math.sqrt(1+(x==y))/2
        cols.append(A.ravel())
    U,s,_=np.linalg.svd(np.column_stack(cols),full_matrices=False)
    U=U[:,s>1e-10];k=U.shape[1];A=U.reshape(d,d,-1,k)
    H=np.zeros((d,len(b[5]),k))
    for j in range(d):
        for t,al in enumerate(b[2]):
            a=list(al);a[j]+=3
            H[:,idx[5][tuple(a)]]+=math.sqrt(math.factorial(a[j])/math.factorial(al[j]))*A[:,j,t]
    D=np.zeros((d,d,len(b[4]),k))
    for t,al in enumerate(b[5]):
        for i,ai in enumerate(al):
            if ai:
                a=list(al);a[i]-=1;D[i,:,idx[4][tuple(a)]]+=math.sqrt(ai)*H[:,t]
    W=(D-D.swapaxes(0,1)).reshape(-1,k);H=H.reshape(-1,k)
    defect=float(np.max(abs(W.T@W-12*H.T@H)))
    eig=np.linalg.eigvalsh(W.T@W)
    assert defect<2e-11 and eig.min()>=72-1e-9 and eig.max()<=720+1e-9
    v=np.random.default_rng(1450+d).normal(size=k);base=W@np.linalg.solve(W.T@W,v)
    err=float(np.max(abs(W.T@base-v)))
    assert err<1e-11
    return dict(d=d,angular_rank=k,lower_squared=float(eig.min()),upper_squared=float(eig.max()),curl_gram_error=defect,right_inverse_residual=err)
if __name__=='__main__':print(json.dumps([run(d) for d in (2,3,4,5)],indent=2))
