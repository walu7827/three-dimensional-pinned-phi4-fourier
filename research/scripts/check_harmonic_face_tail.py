"""Bare harmonic ray-limit tail, unit free ends. No sampling or time cutoff."""
import json
import numpy as np

def slab(m,k,one=False):
    c=np.cos(2*np.pi*np.arange(m)/m)
    masses=np.array([1.]) if one else (5-2*c[:,None]-2*c[None,:]).ravel()
    u=np.array([32.,128.,512.,2048.,8192.]); out=np.zeros(len(u))
    th=(np.arange(k)+.5)*np.pi/k
    for a in masses:
        om=np.sqrt(a+2*(1-np.cos(th)));v=np.sin(th)/om
        alpha=4*om*np.sin(th)/((1-np.cos(th))**2+(om+np.sin(th))**2)
        logR=np.log1p(-np.minimum(alpha,1-np.finfo(float).eps))
        j=np.floor((u[:,None]*v+1)/2)
        out+=(np.exp(2*j*logR)*(v*alpha/(2-alpha))).mean(1)/2
    cend=(np.sqrt(masses)+np.sqrt(masses+8)).mean()/(32*np.sqrt(np.pi))
    return dict(M=m,axial=k,one_dimensional=one,c_end=cend,u=u.tolist(),
                scaled_tail=(u**1.5*out/len(masses)).tolist())
if __name__=='__main__':
    r=[slab(1,8192,True),slab(12,2048),slab(24,4096),slab(32,8192)]
    assert abs(r[0]['c_end']-1/(8*np.sqrt(np.pi)))<1e-14
    for q in r: assert abs(q['scaled_tail'][-1]/q['c_end']-1)<.005
    print(json.dumps(r,indent=2))
