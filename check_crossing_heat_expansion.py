"""Full finite-board crossing-window jet about the self-consistent Hartree law.
All coefficients are in h (not lambda=h/epsilon). Quadratic Gram deformation,
changed matched stiffness and the full signed quartic excursion are separate."""
import json
import numpy as np
from check_section_response import layer
from check_mixed_excursion import run as wick
from check_layer_momentum_return import model
from check_excursion_coefficient import triangle

def low(n,M,t,steps):
    _,_,_,K=layer(n,M);N=len(K);C=np.linalg.inv(K);z=C*0;I=np.eye(N)
    s=np.zeros(N);s[:M*M]=1;s[-M*M:]=-1
    A=np.block([[z,I],[-K,-np.diag(abs(s))]]);B=np.block([[z,z],[z,np.diag(s)/M]])
    dA=np.block([[z,z],[6*C**3,z]]);J=C**2
    # Rows are the base, first mass derivative, static stiffness part,
    # new four-cumulant part, and the two occurrences of the first mass part.
    Y=np.zeros((5,2*N,2*N));Y[0]=B
    def rhs(X):
        v=A.T@X+X@A;q=X[0];Y=v.copy()
        P=C@v[0,:N,:N]@C;diag=np.diag(P);j1=-3*np.diag(diag)
        Y[1,:N,:N]-=j1
        Y[2]+=dA.T@q+q@dA
        Y[3,:N,:N]-=9*(np.diag(J@diag)+2*J*P)
        Y[4,:N,:N]+=3*np.diag(np.diag(C@(v[1,:N,:N]-j1)@C))
        return Y
    # Integrate the two primitives of the output along with the coefficients.
    ds=t/steps;integ=np.zeros(5)
    def obs(X):return (X[:,N:,N:].diagonal(axis1=1,axis2=2)@s)/(2*M)
    for j in range(steps):
        k1=rhs(Y);a=Y+ds*k1/2;k2=rhs(a);b=Y+ds*k2/2;k3=rhs(b);c=Y+ds*k3;k4=rhs(c)
        integ+=ds*((1-j/steps)*obs(Y)+2*(1-(j+.5)/steps)*(obs(a)+obs(b))+(1-(j+1)/steps)*obs(c))/6
        Y+=ds*(k1+2*k2+2*k3+k4)/6
    ans=-integ;ans[0]+=.5;return ans

def run(n,M,t):
    vals=low(n,M,t,160);fine=low(n,M,t,320)
    qerr=np.max(abs(vals-fine));assert qerr<1e-7
    # Reuse the same Hartree Wick integral as R135. Divide out the two factors of epsilon.
    a,b=[wick(n,M,k,t)['full']*n for k in [40,80]]
    q=(4*b-a)/3;total=sum(fine[2:])+q
    result=dict(n=n,M=M,t=t,base=float(fine[0]),first=float(fine[1]),stiffness=float(fine[2]),
                fourth_cumulant=float(fine[3]),iterated_first_mass=float(fine[4]),quartic_mesh=[a,b],
                quartic_extrapolated=q,second=float(total),quadratic_mesh_difference=float(qerr))
    if M==1:
        K,e,c,H=layer(n,M);T,p,j0,f=model(n+1,0.,100,4,added_pin=3*e*c);base=.5-triangle(T,f,t)
        assert abs(base-fine[0])<2e-10
        result['gibbs_quotients']=[]
        for h in [.012,.003,.00075]:
            T,p,j0,f=model(n+1,h,100,4,added_pin=3*(e-h)*c);lo=j0==2
            v=.5-triangle(T,f,t);loV=.5-triangle(T[np.ix_(lo,lo)],f[lo],t)
            quot=(v-base-h*fine[1])/h**2
            result['gibbs_quotients'].append(dict(h=h,total=float(quot),quadratic=float((loV-base-h*fine[1])/h**2)))
        assert abs(total-quot)<.015*max(abs(total),.00005),(total,quot)
    return result
if __name__=='__main__':
    print(json.dumps([run(n,M,t) for n,M,t in [(2,1,2.),(3,1,3.),(2,2,2.),(3,2,3.),(3,3,3.)]],indent=2))
