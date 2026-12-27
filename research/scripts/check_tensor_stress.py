"""Finite-dimensional checks of the tensor compatibility and rotation products."""
import json, math,itertools
import numpy as np

def basis(d,k):
    return [tuple(t.count(j) for j in range(d)) for t in itertools.combinations_with_replacement(range(d),k)]
def mat(d,m,r):
    old=list(itertools.product(basis(d,m),basis(d,r)))
    new=list(itertools.product(basis(d,m+1),basis(d,r-1))) if r else []
    at={v:i for i,v in enumerate(new)};a=np.zeros((len(new),len(old)))
    for j,(b,c) in enumerate(old):
        for i in range(d):
            if not c[i]:continue
            v=list(b);u=list(c);v[i]+=1;u[i]-=1
            a[at[tuple(v),tuple(u)],j]+=math.sqrt(v[i]*c[i])
    return a
def run(d,r,m):
    a=mat(d,m-1,r+1);b=mat(d,m,r)
    v=a@a.T;w=b.T@b
    err=float(np.max(abs(v-w-(m-r)*np.eye(len(v)))))
    assert err<1e-12
    s=np.linalg.svd(a,compute_uv=False);good=s[s>1e-8]
    null=len(v)-len(good)
    assert min(good)**2>=max(1,r-m+2)-1e-10 and (m!=r+1 or not null)
    count=None
    if r==m==2:
        pairs=list(itertools.combinations(range(d),2));pows=basis(d,2)
        at={v:i for i,v in enumerate(itertools.product(pows,pows))}
        cols=[]
        for (i,j),(k,l) in itertools.combinations_with_replacement(pairs,2):
            col=np.zeros(len(v))
            for x,z,s1 in [(i,j,1),(j,i,-1)]:
                for y,t,s2 in [(k,l,1),(l,k,-1)]:
                    xx=tuple((axis==x)+(axis==y) for axis in range(d))
                    zz=tuple((axis==z)+(axis==t) for axis in range(d))
                    col[at[xx,zz]]+=s1*s2*math.sqrt((1+(x==y))*(1+(z==t)))
            cols.append(col)
        B=np.column_stack(cols);count=int(np.linalg.matrix_rank(B));assert count==null and np.max(abs(a.T@B))<1e-10
    return dict(d=d,r=r,m=m,defect=err,smallest_nonzero_squared=float(min(good)**2),cokernel=null,angular_span=count)
if __name__=='__main__':print(json.dumps([run(d,r,m) for d in (2,3,4,5) for r in (1,2) for m in range(1,r+2)],indent=2))
