"""R119. Exact transverse-independent polynomial incidence q^3 d_p.
Norms are those of normalized Gaussian Wick monomials with identity covariance.
Counts refer to unreduced coefficient spaces; the theorem restricts by symmetry."""
import json,math,itertools
import numpy as np
def run(v):
    cols=list(itertools.combinations_with_replacement(range(2*v),4));rows={};sq=np.zeros(len(cols))
    def fact(z):return math.prod(math.factorial(z.count(i)) for i in set(z))
    for j,z in enumerate(cols):
        for p in sorted(set(i for i in z if i>=v)):
            a=list(z);a.remove(p);y=tuple(sorted(a+[p-v]*3));a=z.count(p)*math.sqrt(fact(y)/fact(z))
            rows.setdefault(y,[]).append((j,a));sq[j]+=a*a
    collisions=[s for s in rows.values() if len(s)>1]
    assert all(len(s)==2 and abs(s[0][1]-s[1][1])<1e-13 for s in collisions)
    assert len(collisions)==v*(v-1)//2
    compare=None
    if v<=4:
        A=np.zeros((len(rows),len(cols)))
        for i,entries in enumerate(rows.values()):
            for j,x in entries:A[i,j]=x
        U=np.linalg.eigvalsh(A.T@A);compare=[int(sum(U<1e-9)),float(np.sqrt(min(U[U>1e-9])))]
    for s in collisions:
        j,a=s[0];k,b=s[1];assert sq[j]==a*a and sq[k]==b*b
        sq[j]=a*a+b*b;sq[k]=0
    null=int(sum(sq==0));small=float(np.sqrt(min(sq[sq>0])))
    assert null==math.comb(v+3,4)+math.comb(v,2)
    if compare:assert compare[0]==null and abs(small-compare[1])<1e-11
    return dict(sites=v,quartics=len(cols),active_sixth_monomials=len(rows),zero_dimension=null,
                pure_position=math.comb(v+3,4),skew_dimension=len(collisions),
                first_nonzero_singular=small,dense_check=compare)
def counts(n):
    N=n+1;I=np.eye(N);K=I+np.diff(I,axis=0).T@np.diff(I,axis=0);rs=[]
    for i in range(2,n-1):
        for j in range(i+1,n-1):
            if (i,j)>(n-j,n-i):continue
            A=np.zeros((N,N));A[i,j]=1;A[j,i]=-1;A-=A[::-1,::-1].copy();A/=np.linalg.norm(A);rs.append(A)
    layers=np.linalg.eigvalsh(K);result=[]
    # Per horizontal mode the bare spring differs only by a scalar.
    if rs:
        mat=np.array([(A@K-K@A).ravel() for A in rs])
        w=np.sqrt(np.maximum(0,np.linalg.eigvalsh(mat@mat.T)))
        for h in (.1,.25,.5):
            actual=int(sum(w<=h))
            bound=sum(1 for i in range(N) for j in range(i+1,N) if (i-j)%2 and layers[j]-layers[i]<=h+1e-12)
            assert actual<=bound
            result.append(dict(threshold=h,small=actual,available_pairs=bound))
    return dict(n=n,dimension=len(rs),per_transverse_mode=result)
if __name__=='__main__':print(json.dumps(dict(kernel=[run(j) for j in (2,3,4,8,12)],
                   axial_count=[counts(n) for n in (8,16,24,40)]),indent=2))
