"""R108. Integrate the Gaussian momentum in the authentic equal-time end term exactly."""
import json
import numpy as np
from check_interior_heat import reference
from check_reverse import draw
from check_last_force import stats


def run(n,m,count,seed):
    eps=n**-.5;K,Kh,c,A,C,err=reference(n,m,eps);V=len(K)
    chol=np.linalg.cholesky(np.linalg.inv(K));ch=np.linalg.cholesky(np.linalg.inv(Kh))
    qq=C[:V,:V];qp=C[:V,V:];pp=C[V:,V:];tr=pp.trace()
    rng=np.random.default_rng(seed);raw=[];shadow=[];control=[]
    def f(q):
        chi=q**3-3*q*c
        return (-2*eps/m**2)*(((q@qq*q).sum(axis=1)+tr)*((q@qp)*chi).sum(axis=1)
                                -2*((q@qp@pp)*chi).sum(axis=1))
    for i in range(0,count,128):
        b=min(128,count-i);q,p,*_=draw(rng,b,chol,eps);q=q[::2];p=p[::2]
        a=f(q);raw.append(a)
        x=np.c_[q,p];xt=np.c_[q,-p]
        control.append((-2*eps/m**2)*((xt@C)*xt).sum(axis=1)*((q**3-3*c*q)*(x@C[:,V:])).sum(axis=1)-a)
        shadow.append(f(rng.normal(size=(b,V))@ch.T))
    return dict(n=n,M=m,epsilon=eps,seed=seed,independent_states=count,
                actual_static_end=stats(np.concatenate(raw)),free_zero_check=stats(np.concatenate(shadow)),
                raw_minus_integrated_momentum=stats(np.concatenate(control)))


if __name__=='__main__':
    print(json.dumps([run(n,3,24576,10800+10*n) for n in (3,5,8)],indent=2))
