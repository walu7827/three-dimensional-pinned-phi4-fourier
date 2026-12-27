"""Original Gibbs dynamics at exponential times. Independent fit and two held-out heat moments."""
import json
import numpy as np
from check_reverse import stiffness,draw


def run(n,m,ratio,seed,count=1536):
    N=n+1;M2=m*m;K=stiffness(n,m);eps=n**-.5;chol=np.linalg.cholesky(np.linalg.inv(K))
    site=np.repeat(np.arange(N),M2);face=(site==0)|(site==n);ii=~face
    sg=np.sign(n/2-site);wi=(sg*ii)/np.sqrt(M2);wf=(sg*face)/np.sqrt(M2)
    rng=np.random.default_rng(seed);s=1/(n*ratio);dt=n/64
    def obs(q,p):
        l=q@K
        even=np.column_stack([q**2@wi,q**4@wi,p**2@wi,p**4@wi,
                    (p**2*q**2)@wi,q**2@wf,q**4@wf,(q*l)@wi])
        odd=np.column_stack([(p*q)@wi,(p*q**3)@wi,(p**3*q)@wi,
                             (p*l)@wi,(p**3*l)@wi,(p*q**5)@wi])
        b=.5*(p*p-1)@wf
        return even,odd,b
    def step(q,p,h,z):
        h=h[:,None]
        p=p-.5*h*(q@K+eps*q**3);q=q+.5*h*p
        p[:,face]=np.exp(-h)*p[:,face]+np.sqrt(-np.expm1(-2*h))*z
        q=q+.5*h*p;p=p-.5*h*(q@K+eps*q**3);return q,p
    data=[[],[]]; times=[]
    for j in range(count//64):
        q,p,*_=draw(rng,64,chol,eps);q=q[::2].copy();p=p[::2].copy()
        old=obs(q,p);t=rng.exponential(1/s,len(q));times.extend(t)
        st=[(q.copy(),p.copy()),(q,p)]
        for k in range(int(np.ceil(t.max()/dt))):
            a=np.clip(t-k*dt,0.,dt/2);b=np.clip(t-k*dt-dt/2,0.,dt/2)
            u,v=rng.standard_normal((2,len(q),face.sum()))
            sd=np.sqrt(-np.expm1(-2*(a+b)));sd=np.where(sd>0,sd,1.)
            z=((np.exp(-b)*np.sqrt(-np.expm1(-2*a)))[:,None]*u+np.sqrt(-np.expm1(-2*b))[:,None]*v)/sd[:,None]
            st[0]=step(*st[0],a+b,z)
            st[1]=step(*step(*st[1],a,u),b,v)
        for idx,state in enumerate(st):
            end=obs(*state);data[idx].append((old,end))
    def result(recs,level):
        old,end=[[np.concatenate([e[which][i] for e in recs]) for i in range(3)] for which in (0,1)]
        rows=[]
        for i,par in enumerate((1,-1)):
            dx=end[i]-old[i]
            # Mirror exchange under equilibrium time reversal; b is even.
            cross=(old[i]*end[2][:,None]+par*end[i]*old[2][:,None])/2
            nfit=count//3
            mat=dx[:nfit].T@dx[:nfit]/(2*nfit)
            scale=np.sqrt(np.diag(mat));g=mat/np.outer(scale,scale)
            lam,v=np.linalg.eigh(g);keep=lam>1.e-10
            vec=(v[:,keep]@((v[:,keep].T@(cross[:nfit].mean(0)/scale))/lam[keep]))/scale
            vec/=np.sqrt(vec@mat@vec)
            def estimate(kill=-1):
                keep=(np.arange(nfit)%16)!=kill
                left=slice(nfit,2*nfit);right=slice(2*nfit,3*nfit)
                le=(cross[left][keep]@vec).mean();ri=(cross[right][keep]@vec).mean()
                inc=((dx[left][keep]@vec)**2).mean()/4+((dx[right][keep]@vec)**2).mean()/4
                return np.array([le*ri/(s*inc),inc,(le+ri)/2])
            est=estimate();jack=np.array([estimate(i) for i in range(16)]);err=np.sqrt(15*np.mean((jack-jack.mean(0))**2,axis=0))
            rows.append(dict(parity=par,features=len(vec),whitened_rank=int(keep.sum()),fit_direction=vec.tolist(),
                         heldout_cross_product_charge=float(est[0]),jackknife_se=float(err[0]),
                         heldout_displacement=float(est[1]),heat_moment=float(est[2]),heat_moment_se=float(err[2])))
        return dict(steps_per_crossing=level,rows=rows)
    return dict(n=n,M=m,seed=seed,epsilon=eps,s=s,independent_states=count,mean_random_time=float(np.mean(times)),
                max_random_time=float(np.max(times)),fit=count//3,heldout_per_half=count//3,
                levels=[result(data[i],64*(i+1)) for i in range(2)])


if __name__=='__main__':
    print(json.dumps([run(n,3,r,111000+10*n+r) for n in (3,5) for r in (1,2)],indent=2))
