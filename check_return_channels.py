"""R109. Resolve two-leg grazing differences into zero-face cycles and potential differences.
The dispersion in this independent geometry check is the bare 3D Neumann slab.
"""
import json
import numpy as np


def calc(n,dxy):
    N=n+1;j=np.arange(N);eps=n**-.5;omega=np.sqrt(1+dxy+4*np.sin(np.pi*j/(2*N))**2)
    a=np.sqrt(2/N)*np.cos(np.pi*j/(2*N));a[0]=1/np.sqrt(N)
    ix,iy=np.where((j[:,None]<j)&((j[:,None]+j)%2==1)&(abs(omega[:,None]-omega)<=eps))
    edges=len(ix);cols=np.arange(edges); B=np.zeros((N,edges));B[ix,cols]=-1;B[iy,cols]=1
    weights=a[ix]*a[iy];F=B*weights
    lap=F@F.T;lam,O=np.linalg.eigh(lap)
    live=lam>lam.max()*1e-13;rank=int(live.sum())
    V=(F.T@O[:,live])/np.sqrt(lam[live])
    rng=np.random.default_rng(109000+n+dxy);x=rng.normal(size=edges)
    cyc=x-V@(V.T@x)
    sign=(-1.)**j
    # Build both physical faces and both difference polarizations directly.
    def measure(c,antisymmetric):
        vals=[]
        for face in (a,sign*a):
            u=np.zeros(N);np.add.at(u,ix,(1 if antisymmetric else -1)*face[iy]*c)
            np.add.at(u,iy,face[ix]*c)
            vals.append(u)
        return np.concatenate(vals)
    # The plus case is converted to an oriented incidence by parity; for arbitrary j<l
    # the corresponding edge coefficient picks up the parity at its larger endpoint.
    ea=np.linalg.norm(measure(cyc,False));eb=np.linalg.norm(measure(sign[iy]*cyc,True))
    assert max(ea,eb)<1e-9 and rank==N-1
    dw=omega[iy]-omega[ix]
    return dict(n=n,transverse_dispersion=dxy,g=eps,pairs=edges,both_polarizations=2*edges,
                face_free_dimension=2*(edges-rank),residual_dimension=2*rank,
                smallest_retained_gap=float(dw.min()),full_inverse_norm=float(1/dw.min()),
                norm_on_compressed_potentials=float(np.linalg.norm(V.T@((sign[iy]/dw)[:,None]*V),ord=2)),
                cycle_face_defect=max(ea,eb))


if __name__=='__main__':
    print(json.dumps([calc(n,dxy) for n in (12,24,48,96,160) for dxy in (0,4,8)],indent=2))
