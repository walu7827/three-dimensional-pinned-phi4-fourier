"""Static harmonic half-slab Hankel trial, both faces and normalized lateral trace.
Compute trial cost, cut overlap, and the norm of the force-row mismatch."""
import json, numpy as np

def compute(n,M,m):
    assert n>2*(m+3)
    k=2*np.pi*np.arange(M)/M;a=7-2*np.cos(k[:,None])-2*np.cos(k[None,:])
    rows=[]
    for k0,mult in zip(*np.unique(np.round(a,12),return_counts=True)):
        w=mult/M**2
        K=np.diag(np.full(n+1,k0))-np.eye(n+1,k=1)-np.eye(n+1,k=-1)
        K[0,0]-=1;K[-1,-1]-=1
        e=np.eye(1,n+1)[0];v=e[1:].copy();v[0]=1/9;b=v.copy()
        for j in range(m):
            v=((7-k0)*v+2*np.r_[0,v[:-1]]+2*np.r_[v[1:],0])/9
            b+=v
        x=np.r_[0,b];ds=np.r_[b[0],b[1:]-b[:-1],-b[-1]]
        A=e-ds;c=np.r_[-b[0],A[:-1]-A[1:]]
        cost=(ds@ds+c@np.linalg.solve(K,c))/2
        residual=c-K@x;err=residual@np.linalg.solve(K,residual)/2
        target=1/(k0+2+np.sqrt((k0+2)**2-16))
        rows.append((w,cost,b[0]/2,err,target))
    rows=np.array(rows);weight=rows[:,0]
    assert abs(weight.sum()-1)<1.e-13
    kap,d,l2,target=weight@rows[:,1:]
    assert kap>=target-2e-13 and d<=target+2e-13
    return dict(n=n,M=M,m=m,kappa=kap,d=d,target=target,face_force_mismatch=np.sqrt(max(l2,0)),
                delta_resistance_static=1/target-(2*d-kap)/d**2)
if __name__=='__main__':
    out=[]
    for M in (8,16,32):
        series=[compute(56,M,b) for b in (0,1,2,4,8,16)]
        assert abs(series[-1]['kappa']-series[-1]['target'])<1e-6
        out.extend(series)
    print(json.dumps(out,indent=2))
