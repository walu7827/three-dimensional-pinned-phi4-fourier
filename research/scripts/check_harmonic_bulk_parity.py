"""Scaling experiment for the even/odd pieces of the constant-age preparation.
Uses exact finite Hartree slabs. This is a reference calculation only."""
import numpy as np,json
def run(n,M):
    I=np.eye(n+1);z=I*0;l=n+1;K0=I+np.diff(I,axis=0).T@np.diff(I,axis=0)
    c=np.ones(l)*.2;v=np.cos(2*np.pi*np.arange(M)/M)
    masses,count=np.unique(np.round(4-2*v[:,None]-2*v,12),return_counts=True)
    for _ in range(150):
        k=K0+3*n**-.5*np.diag(c)
        cs=sum(w*np.diag(np.linalg.inv(k+a*I)) for a,w in zip(masses,count))/M**2
        if np.max(abs(c-cs))<1e-14:break
        c=(cs+c)/2
    s=np.zeros(l);s[0]=1;s[-1]=-1;B=np.block([[z,z],[z,np.diag(s)/M]])
    ev=od=trace=boundary=allend=0.
    for a,w in zip(masses,count):
        K=k+a*I;A=np.block([[z,I],[-K,-np.diag(abs(s))]])
        lam,V=np.linalg.eig(A);U=np.linalg.inv(V)
        X=(U.T@(-(V.T@B@V)/(lam+lam[:,None]))@U).real
        assert np.max(abs(A.T@X+X@A+B))<2e-9
        C=np.block([[np.linalg.inv(K),z],[z,I]])
        E=((V*np.exp(lam*n))@U).real;odd=X.copy();odd[:l,:l]=0;odd[l:,l:]=0
        even=X-odd
        def dot(x,y):return w*np.sum((C@x@C)*y)/2
        ev+=dot(even,even);od+=dot(odd,odd);trace+=dot(B,X)
        boundary+=dot(odd,odd-E.T@odd@E)/n
        allend+=dot(even-odd,X-E.T@X@E)/n
    return dict(n=n,M=M,even_over_sqrt_n=float(np.sqrt(ev/n)),odd_over_sqrt_n=float(np.sqrt(od/n)),
                harmonic_dc=float(.5-trace),crossing_heat=float(.5-trace+allend),
                omitted_even_correction=float(allend+boundary),odd_endpoint_square=float(boundary))
if __name__=='__main__':print(json.dumps([run(n,m) for n,m in [(8,6),(16,12),(24,16),(32,24),(48,32)]],indent=2))
