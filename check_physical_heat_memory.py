"""R117. Triangle heat readout on actual Gibbs trajectories. Paired true and
Hartree forces, same original draw, two steps sharing the exact OU increment."""
import json,numpy as np
from check_section_response import layer
from check_reverse import draw

def run(n,m,seed,count=768,batch=32):
    K,e,c,H=layer(n,m);d=m*m;rng=np.random.default_rng(seed)
    face=np.r_[0:d,n*d:(n+1)*d];sg=np.repeat([1.,-1.],d);chol=np.linalg.cholesky(np.linalg.inv(K))
    times=np.array([.5,1.,2.])*n
    heat=lambda p:np.sqrt(n)/(2*m)*(p[:,face]**2@sg)
    def evolve(q,p,h,no,tr):
        F=(lambda q:q@K+e*q**3) if tr else (lambda q:q@H)
        p-=h/2*F(q);q+=h/2*p;p[:,face]=np.exp(-h)*p[:,face]+np.sqrt(-np.expm1(-2*h))*no
        q+=h/2*p;p-=h/2*F(q)
    out=[]
    for _ in range(count//batch):
        q,p,*_=draw(rng,batch,chol,e);q=q[::2];p=p[::2];src=heat(p)
        states=[[(q.copy(),p.copy()) for tr in (0,1)] for level in (0,1)]
        area=np.zeros((2,2,batch,3))
        for a in range(32*n):
            x,y=rng.normal(size=(2,batch,len(face)));v=np.exp(-1/32)
            for j,states0 in enumerate(states):
                h=1/(16*(j+1))
                for tr,(q,p) in enumerate(states0):
                    for ix,z in enumerate([(v*x+y)/np.sqrt(1+v**2)] if j==0 else [x,y]):
                        t=a/16+ix*h
                        old=heat(p)[:,None]*np.maximum(0,1-t/times)
                        evolve(q,p,h,z,tr)
                        new=heat(p)[:,None]*np.maximum(0,1-(t+h)/times)
                        area[j,tr]+=src[:,None]*(old+new)*h/(2*n)
        out.append(area)
    a=np.concatenate(out,axis=2)
    def report(x):
        return dict(mean=x.mean(0).tolist(),se=(x.std(0,ddof=1)/np.sqrt(len(x))).tolist())
    diff=a[:,1]-a[:,0]
    return dict(n=n,M=m,epsilon=e,seed=seed,count=count,physical_times=times.tolist(),
                observable='correlation term before its minus sign in net heat',
                true_fine=report(a[1,1]),true_minus_hartree=report(diff[1]),
                paired_fine_minus_coarse_for_difference=report(diff[1]-diff[0]))
if __name__=='__main__':
    print(json.dumps([run(n,m,11700+n*10+m) for n,m in ((3,3),(4,3),(5,4))],indent=2))
