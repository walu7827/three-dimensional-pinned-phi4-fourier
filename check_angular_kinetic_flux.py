"""Independent finite-velocity check of reciprocity, the local heat balance and
the predicted angular profile. This is the effective equation, not the slab."""
import json
import numpy as np
from check_crossing_tail import velocities, exponential


def run(shape,width,ell):
    v,R,h,mirror,A=velocities(shape,width)
    q=np.indices(shape).reshape(3,-1).T
    k=(q+[.5,0,0])*(2*np.pi/np.array(shape));omega=np.sqrt(7-2*np.cos(k).sum(1))
    # Finite Gaussian resonance broadening does not conserve the energy
    # exactly. Enforce both known invariants only for this discrete check.
    U=np.linalg.qr(np.stack([np.ones(len(v)),1/omega],axis=1))[0]
    P=np.eye(len(v))-U@U.T;A=P@A@P
    A=(A+A.T)/2
    M=shape[1]*shape[2];labels=q[:,1]*shape[2]+q[:,2]
    modes=np.eye(M)[labels]
    I=np.eye(len(v));pos=v>0;neg=~pos
    face=I-R[:,None]*I[mirror];Z=-A/v[:,None];E=exponential(ell*Z)
    B=face.copy();B[neg]=face[neg]@E
    y0=np.linalg.solve(B,.5*np.sign(v)[:,None]*(1-R)[:,None]*modes)
    ye=E@y0
    def spec(weights):
        L=y0@weights;rr=ye@weights;w=weights[labels]
        f=np.where(neg, .5*(-v)*(1-R)*(.5*w-L),
                       -.5*v*(1-R)*(-.5*w-rr))
        return np.bincount(labels,weights=f,minlength=M)/shape[0]
    G=np.stack([spec(w) for w in np.eye(M)],axis=1)
    j=spec(np.ones(M));assert np.max(abs(G-G.T))<3e-9
    assert np.max(abs(j-G.sum(0)))<3e-9
    W=np.array([float(z//shape[2]==0) for z in range(M)])-1/shape[1]
    m=W[labels];H=y0.sum(1)
    # For phi=sin(2*pi*x/ell), the boundary terms are zero. Integrate each
    # sign of the local identity independently to test v*d_x H = -A H.
    from numpy.polynomial.legendre import leggauss
    xs,ws=leggauss(24);loss=0.;flow=0.;bulkread=0.
    for x,wt in zip((xs+1)*ell/2,ws*ell/2):
        yy=exponential(x*Z)@H
        loss+=wt*np.sin(2*np.pi*x/ell)*np.mean(m*(A@yy))
        flow+=wt*(2*np.pi/ell)*np.cos(2*np.pi*x/ell)*np.mean(m*v*yy)
        bulkread+=wt*np.mean(v*yy)/ell
    assert abs(loss-flow)<3e-9 and abs(bulkread-j.mean())<3e-8
    raw='angular-average per transverse label'
    return dict(shape=shape,ell=ell,resonance_width=width,normalization=raw,
                energy_and_number_invariant_error=float(abs(A@U).max()),
                conductance=float(j.mean()),angular_density=j.reshape(shape[1:]).tolist(),
                angular_reciprocity_error=float(abs(G-G.T).max()),
                bulk_flux_read_error=float(abs(bulkread-j.mean())),
                weighted_local_collision=float(loss),weighted_local_flux_divergence=float(flow),
                harmonic_angular_density=np.bincount(labels,weights=v*h,minlength=M).__truediv__(shape[0]).tolist())


if __name__=='__main__':
    print(json.dumps([run(s,w,L) for s,w,L in [((4,4,4),.16,1.),((6,4,4),.16,3.),
                                               ((6,6,6),.12,3.),((6,6,6),.2,5.)]],indent=2))
