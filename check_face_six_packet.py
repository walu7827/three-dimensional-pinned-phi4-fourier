"""Finite three-dimensional same-bath Hartree fourth-to-sixth packet. The
two-momentum readout is unchanged by projecting out the potential gradients at both ends."""
import json
import numpy as np
from check_section_response import layer
from check_first_covariance import expm

def run(n,m):
    K,e,c,H=layer(n,m);L=len(K);I=np.r_[np.arange(m*m),np.arange(L-m*m,L)];sg=np.repeat([1.,-1.],m*m)
    C=np.linalg.inv(H);E=np.eye(L);Z=0*E;F=Z.copy();F[I,I]=1.
    cov=np.block([[C,Z],[Z,E]]);drift=np.block([[Z,E],[-H,-F]])
    target2=48*np.sum(np.diag(C)[I]**4)/m**2;theory=9*e*e*target2;rows=[]
    for u in [.001,.002,.1,.5*n,n,2*n]:
        cross=cov@expm(u*drift.T);v=0.
        for a,i in enumerate(I):
            # Matrix indices below are parent j (row) and original bath f (column).
            pq=cross[L:,:][:,I];pp=cross[L:,:][:,I+L];b=pq[i];bp=pp[i]
            q=cross[i,I];qp=cross[i,I+L]
            perm=pp*b*b*q+2*pq*bp*b*q+pq*b*b*qp
            v+=sg[a]*np.sum(C[i,:,None]**3*perm*sg[None,:])
        v*=144*e*e/m**2
        rows.append(dict(u=u,pairing=float(v),relative_to_quadratic_jet=float(v/(theory*u*u))))
    assert abs(rows[0]['relative_to_quadratic_jet']-1)<.005
    return dict(n=n,M=m,epsilon=e,quadratic_coefficient=float(theory),rows=rows)
if __name__=='__main__':print(json.dumps([run(3,2),run(5,3),run(7,4)],indent=2))
