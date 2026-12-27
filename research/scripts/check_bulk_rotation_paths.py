"""Open 3D slabs, original Gibbs starts, common two-face noise. Test an
interior rotation path identity and the signed first variation at t=n."""
import json
import numpy as np
from check_reverse import draw
from check_section_response import layer

def case(n,m,seed,count=96):
    K,eps,c,H=layer(n,m);N=len(K);M2=m*m;face=np.r_[:M2,n*M2:N]
    rng=np.random.default_rng(seed);chol=np.linalg.cholesky(np.linalg.inv(K))
    # The first two Neumann terms of (372), in physical coordinates.
    S=np.zeros_like(K)
    for j in range(1,n):
        for x in range(m):
            for y in range(m):
                i=j*M2+x*m+y
                for dj,dx,dy,w in [(1,0,0,1/9),(2,0,0,2/81),(1,1,0,1/81),(1,-1,0,1/81),(1,0,1,1/81),(1,0,-1,1/81)]:
                    if j-dj<1:continue
                    l=(j-dj)*M2+((x+dx)%m)*m+(y+dy)%m
                    S[i,l]+=w;S[l,i]-=w
    i,l=np.where(np.tril(S)!=0);coeff=1.5*eps*S[i,l]/m
    def B(q,p):
        return ((q[:,l]**2-q[:,i]**2)*p[:,i]*p[:,l])@coeff
    def B1(q,p,v,w):
        return (2*(q[:,l]*v[:,l]-q[:,i]*v[:,i])*p[:,i]*p[:,l]+
                (q[:,l]**2-q[:,i]**2)*(w[:,i]*p[:,l]+p[:,i]*w[:,l]))@coeff
    def chi(q):return eps*(q**3-3*c*q)
    def rot(q,p):return np.sum((p@S)*(q@K+eps*q**3),axis=1)/(2*m)
    def drift(q,p):return np.sum((p@S)*(p@K),axis=1)/(2*m)+B(q,p)
    def step(q,p,z,h,lam,v=None,w=None):
        vmode=v is not None
        for part in (0,1):
            if vmode:w-=.5*h*(v@H+chi(q))
            p-=.5*h*(q@H+lam*chi(q))
            if part==0:
                q+=h*p/2
                if vmode:v+=h*w/2;w[:,face]*=np.exp(-h);v+=h*w/2
                p[:,face]=np.exp(-h)*p[:,face]+np.sqrt(-np.expm1(-2*h))*z
                q+=h*p/2
    arr=[];diff=[];dt=1/32;dec=np.exp(-dt)
    for _ in range(count//16):
        q,p,*_=draw(rng,16,chol,eps);q=q[::2];p=p[::2]
        base=B(q,p);t0=rot(q,p);outputs=[]
        fine_noise=rng.normal(size=(32*n,16,len(face)))
        for level in (0,1):
            h=2*dt if level==0 else dt
            noise=(dec*fine_noise[::2]+fine_noise[1::2])/np.sqrt(1+dec**2) if level==0 else fine_noise
            # Same data at lambda=0,1 and positive perturbations of zero.
            states=[(q.copy(),p.copy()) for _ in range(7)]
            v=np.zeros_like(q);w=np.zeros_like(q);vals=[0.,1.,.2,.1,.05,.025,.0125]
            old=drift(q,p);acc=0.
            for z in noise:
                for j,((x,y),lm) in enumerate(zip(states,vals)):
                    step(x,y,z,h,lm,v if j==0 else None,w if j==0 else None)
                end=drift(*states[1]);acc=acc+h/2*(old+end);old=end
            b=np.array([B(*st) for st in states]);tangent=B1(*states[0],v,w)
            outputs.append([rot(*states[1])-t0-acc,base*(b[1]-b[0]),base*tangent,
                            (-3*b[0]+4*b[3]-b[2])/.2-tangent,(-3*b[0]+4*b[4]-b[3])/.1-tangent,
                            b[6]-b[0]-.0125*tangent])
        arr.append(np.asarray(outputs).transpose(2,0,1))
    a=np.concatenate(arr);rms=np.sqrt((a**2).mean(0))
    assert rms[1,0]<.42*rms[0,0] and rms[1,4]<.45*rms[1,3]
    return dict(n=n,M=m,eps=eps,seed=seed,samples=count,time=n,steps=[16,32],
        rotation_drift_rms=rms[:,0].tolist(),signed_lag_true_minus_hartree=a[:,:,1].mean(0).tolist(),
        signed_first_variation=a[:,:,2].mean(0).tolist(),signed_lag_and_variation_se=(a[:,1,1:3].std(0,ddof=1)/np.sqrt(count)).tolist(),
        forward_quadratic_difference_rms_at_point1_and_point05=rms[:,3:5].tolist(),
        heldout_point0125_linear_prediction_rms=rms[:,5].tolist())
if __name__=='__main__':
    print(json.dumps([case(6,3,123603),case(8,3,123803),case(8,4,123804)],indent=2))
