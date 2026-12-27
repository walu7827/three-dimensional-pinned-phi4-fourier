"""R85. Auxiliary quadratures and open-slab coefficient identities."""
import json
import numpy as np
from check_passage_band import flat
from check_return_trace import slab


def phases(n, shift, k, sign):
    t = 2*np.pi*(np.arange(n)+shift)/n
    cp = [np.cos(q/2+t) for q in k]
    cm = [np.cos(q/2-t) for q in k]
    for a,b in zip(cp[0],cm[0]):
        yield (np.sqrt(7-2*(a+cp[1][:,None]+cp[2])) +
               sign*np.sqrt(7-2*(b+cm[1][:,None]+cm[2])))


def masses(n, shift):
    # Fixed centers, no maximization over the target.
    kflat,uflat,_ = flat()
    pi = np.full(3,np.pi)
    u = 2*np.sqrt(7)
    widths = 2.**(-np.array([7,9,11,13]))
    def scaled(k,center):
        hits = np.zeros(len(widths))
        for line in phases(n,shift,k,1):
            hits += [np.count_nonzero(abs(line-center)<=r) for r in widths]
        return (hits/n**3/np.sqrt(widths)).tolist()
    corner = scaled(pi,u)
    edge = scaled(kflat,uflat)
    shifted = []
    for r in widths:
        k = pi - [0,0,np.sqrt(r)]
        hits = sum(np.count_nonzero(abs(line-u)<=r) for line in phases(n,shift,k,1))
        shifted.append(float(hits/n**3/np.sqrt(r)))
    opp = []
    for d in (0.,2**-4,2**-7,2**-10):
        m = max(np.max(abs(line)) for line in phases(n,shift,[d,0,0],-1))
        assert m <= d+1e-13 and (d>0 or m==0)
        opp.append(dict(distance=d,max_abs_pair_frequency=float(m)))
    return dict(grid=n,offset=shift,r=widths.tolist(),corner=corner,
                moving_away_by_sqrt_r=shifted,flat=edge,opposite=opp)


def apply(x, a, which):
    return np.moveaxis(np.tensordot(a,x,axes=(1,which)),0,which)


def transfer(n,seed):
    # Four ordered legs. The specified transverse momenta sum to zero.
    g = slab(n)
    ks = [(1,0),(n-1,0),(0,1),(0,n-1)]
    c = [g[k] for k in ks]
    m = n+1
    rows = [np.pad(np.linalg.inv(t[m:,:m]),((0,0),(0,m))) for t in c[:2]]
    def read(x):
        return np.einsum('ia,ib,abcd->icd',*rows,x,optimize=True)/n
    def gen(x, adj, legs):
        return sum(apply(x,c[i].T if adj else c[i],i) for i in legs)
    rng = np.random.default_rng(seed)
    def sample():
        z = rng.standard_normal((2*m,)*4)+1j*rng.standard_normal((2*m,)*4)
        return z/np.linalg.norm(z)
    x,y = sample(),sample()
    lhs = np.vdot(read(x),read(gen(y,False,range(2))))
    moved = np.vdot(read(gen(x,True,range(2))),read(y))
    right = np.vdot(read(x),read(gen(y,False,range(4))))
    left = -np.vdot(read(gen(x,True,range(4))),read(y))
    scale = sum(map(abs,[lhs,moved,right,left]))
    defect = abs(lhs-moved-right-left)/scale
    assert defect<1e-12
    # Treating the damped full generator as skew changes the third term.
    wrong = np.vdot(read(gen(x,False,range(4))),read(y))
    wrong_defect = abs(lhs-moved-right-wrong)/scale
    # Products of two sine rows are even, with zero face values.
    def extend(z):
        w = z.copy()
        w[[0,-1]]=0
        return np.fft.fft(np.concatenate([w,w[-2:0:-1]]),axis=0,norm='ortho')
    a,b = read(x),read(y)
    paired = np.vdot(a[1:-1],b[1:-1])
    p_err = abs(np.vdot(extend(a),extend(b))/2-paired)/(np.linalg.norm(a)*np.linalg.norm(b))
    assert p_err<1e-12
    return dict(n=n,seed=seed,transverse=ks,normalized_complex_terms=[
        [float(z.real/scale),float(z.imag/scale)] for z in (lhs,moved,right,left)],
        defect=float(defect),wrong_skew_defect=float(wrong_defect),even_extension_error=float(p_err))


if __name__=='__main__':
    data = dict(phase_model="unit bulk g and mass, same-sign mass divided by sqrt(r)",
                quadrature=[masses(n,s) for n,s in ((96,.13),(160,.37),(256,.11))],
                matrix_model="open Hartree g=nu=friction=1, M=n, n epsilon^2=1; "
                             "terms in (2090) order, divided by sum of moduli",
                transfer=[transfer(n,8500+n) for n in (3,5,8)])
    print(json.dumps(data,indent=2,allow_nan=False))
