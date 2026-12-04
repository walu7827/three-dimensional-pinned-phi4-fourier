"""R121, open and periodic one-column anharmonic Gibbs transfer matrices."""
import json,numpy as np

def case(n,e,order):
    x,w=np.polynomial.hermite.hermgauss(order);x*=np.sqrt(2);v=np.sqrt(w*np.exp(-e*x**4/4))
    d=x[None,:]-x[:,None];B=v[:,None]*np.exp(-d*d/2)*v[None,:]
    B/=np.linalg.eigvalsh(B)[-1]
    B1=B*d;B2=B*d*d;M=n-2
    vs=[v]
    for _ in range(n):vs.append(B@vs[-1])
    Z=v@vs[n]
    diag=np.array([vs[i]@B2@vs[n-i-1]/(2*Z) for i in range(1,n-1)])
    near=np.array([vs[i]@B1@B1@vs[n-i-2]/(4*Z) for i in range(1,n-2)])
    H=np.diag(diag)+np.diag(near,1)+np.diag(near,-1)
    N=n+1;power=lambda i:np.linalg.matrix_power(B,i)
    per=2*np.trace(power(N))/(np.trace(B2@power(N-1))+np.trace(B1@B1@power(N-2)))
    t=np.linalg.solve(H,np.ones(M));assert np.max(abs(H@t-1))<1e-11
    return dict(n=n,eps=e,order=order,periodic_dual=float(per),open_dual=t.tolist(),
        distance_to_edge=list(np.minimum(np.arange(M),np.arange(M)[::-1]).astype(int).tolist()),
        abs_difference=np.abs(t-per).tolist(),gram_eigenvalue_range=np.linalg.eigvalsh(H)[[0,-1]].tolist())
if __name__=='__main__':
    rows=[case(n,n**-.5,o) for n in (8,16,24,40) for o in (96,128)]
    for a,b in zip(rows[::2],rows[1::2]):
        assert np.max(np.abs(np.array(a['open_dual'])-b['open_dual']))<5e-9
    print(json.dumps(rows,indent=2))
