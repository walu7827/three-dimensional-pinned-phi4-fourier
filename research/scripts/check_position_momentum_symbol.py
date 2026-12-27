"""Finite real-polynomial check of the signed normal form. The continuum
sampling checks a harmonic averaging mechanism only, on conserved momenta.
It does not substitute for the measured original response."""
import itertools,json,numpy as np
def smooth(x):
    a=np.clip((abs(x)-.02)/.02,0,1)
    def s(t):return np.exp(-1/np.maximum(t,1.e-5))
    return s(1-a)/(s(a)+s(1-a))
def real_check(w,seed):
    w=np.array(w);j=len(w);s=np.array(list(itertools.product([-1,1],repeat=j)))
    phase=s@w;fac=(-1)**(j//2)*s.prod(1)
    m=1 if j==2 else 2*np.prod(1-smooth(phase[s.sum(1)==2]))-1
    b=1-fac*m
    assert np.max(abs(b[abs(phase)<=.02]),initial=0)<1e-14
    z=np.divide(b,1j*phase,out=np.zeros_like(phase,dtype=complex),where=abs(phase)>1.e-12)
    rng=np.random.default_rng(seed);q,p=rng.normal(size=(2,300,j))
    def val(q,p):
        return (np.prod(q[:,None,:]+1j*s*p[:,None,:],axis=2)@z).real/2**j
    t=1.e-5
    def flow(t):return q*np.cos(w*t)-p*np.sin(w*t),q*np.sin(w*t)+p*np.cos(w*t)
    v=val(q,p);res=q.prod(1)-m*p.prod(1)-(val(*flow(t))-val(*flow(-t)))/(2*t)
    assert max(abs(res))<3.e-8 and max(abs(v+val(q,-p)))<1.e-10
    return dict(frequencies=w.tolist(),m=float(m),small_phases=int(sum(abs(phase)<.02)),max_identity_error=float(max(abs(res))))
def bulk(j,seed):
    rng=np.random.default_rng(seed);k=rng.uniform(-np.pi,np.pi,(16384,j-1,3))
    k=np.concatenate([k,-k.sum(1,keepdims=True)],axis=1)
    w=np.sqrt(1+2*(1-np.cos(k)).sum(2))
    weight=(np.sin(k[:,:,0]).sum(1))**2
    s=np.array(list(itertools.product([-1,1],repeat=j)));freq=w@s.T
    ret=[]
    for t in [4,16,64,256]:
        v=weight*np.mean(np.sinc(freq*t/(2*np.pi))**2,axis=1)
        ret.append(float(np.mean(v)/np.mean(weight)))
    return dict(j=j,seed=seed,tuples=len(k),times=[4,16,64,256],normalized_variances=ret)
if __name__=='__main__':
    tests=[[1,1.001],[1.2,2.7],[1,1.002,2.8,2.804],[1.01,1.11,1.23,3.35],
           [1.01,1.11,1.23,3.38],[1.01,1.11,1.23,3.42],[1.1,1.4,1.7,2.0]]
    print(json.dumps(dict(real=[real_check(w,14730+i) for i,w in enumerate(tests)],
                         continuum=[bulk(j,14740+j+b) for j in [4,6] for b in [0,10]]),indent=2))
