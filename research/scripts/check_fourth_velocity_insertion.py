"""At the Hartree point solve the mixed fourth cumulant tensor ODE, then
independently propagate a single backward velocity probe in the time integral."""
import numpy as np
import itertools,json
from check_section_response import layer

def run(n,M,k,em,times,steps):
    _,eps,c,H=layer(n,M);N=n+1;D=M*M
    grid=np.indices((M,M))[0].ravel()
    u=np.cos(2*np.pi*k*grid/M);u/=np.linalg.norm(u)
    proj=np.kron(np.eye(N),u[:,None]);K=proj.T@H@proj
    B=np.zeros(N);B[0]=B[-1]=1;zz=np.zeros((N,N))
    A=np.block([[zz,np.eye(N)],[-K,-np.diag(B)]])
    S=np.block([[np.linalg.inv(K),zz],[zz,np.eye(N)]])
    Z=0*S
    if em==k: Z[N,N]=1;Z[-1,-1]=-1
    p=np.zeros(2*N);p[N+1]=1
    dt=1/steps;P=np.eye(2*N);v=P.copy()
    for l in range(1,14):v=v@(dt*A)/l;P+=v
    # For a single real transverse direction, the four local legs contribute sum u^4.
    contact=float(np.sum(u**4));fac=-6*eps*contact
    Y=0*S;W=np.zeros((2*N,)*4)
    def deriv(Y,W):
        v=np.tensordot(A,W,axes=1)
        # W, hence the source-free tensor, is symmetric in the unmarked slots.
        v=sum(np.moveaxis(v,0,j) for j in range(4))
        f=np.zeros_like(W)
        for i in range(N):
            a=np.einsum('i,j,k->ijk',Y[i],S[i],S[i])
            f[N+i]=a+a.swapaxes(0,1)+a.swapaxes(0,2)
        v+=fac*sum(np.moveaxis(f,0,j) for j in range(4))
        return A@Y+Y@A.T+Z,v
    ys=[Y.copy()];hs=[p.copy()];z=[];ns=round(max(times)*steps)
    for j in range(1,ns+1):
        y1,w1=deriv(Y,W);y2,w2=deriv(Y+dt*y1/2,W+dt*w1/2)
        y3,w3=deriv(Y+dt*y2/2,W+dt*w2/2);y4,w4=deriv(Y+dt*y3,W+dt*w3)
        W+=dt*(w1+2*w2+2*w3+w4)/6;Y+=dt*(y1+2*y2+2*y3+y4)/6
        ys.append(Y.copy());hs.append(P.T@hs[-1])
        if j in [round(t*steps) for t in times]:
            vals=[np.sum(x[N:]*(S[:N]@x)**2*(ys[j-s][:N]@x)) for s,x in enumerate(hs)]
            q=12*fac*dt*(sum(vals)-(vals[0]+vals[-1])/2)
            z.append([float(q),float(W[(N+1,)*4])])
    return np.array(z)
if __name__=='__main__':
    out=[]
    for n,M,k,em in [(3,2,0,0),(3,2,1,1),(3,2,0,1),(4,3,1,1)]:
        ts=[n,2*n];c=run(n,M,k,em,ts,32);f=run(n,M,k,em,ts,64)
        assert np.max(abs(f[:,1]-f[:,0]))<2e-6
        out.append(dict(n=n,M=M,read_mode=k,drive_mode=em,times=ts,impulse=f[:,0].tolist(),
                        cumulant_ode=f[:,1].tolist(),coarse_minus_fine=(c-f).tolist()))
    print(json.dumps(out,indent=2))
