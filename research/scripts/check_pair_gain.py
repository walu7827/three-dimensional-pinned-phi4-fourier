"""R88. Two-site Gibbs projection, ordered exchange count, periodic short kernels."""
import json
import itertools as it
import numpy as np
from check_return_trace import expm

K0 = np.array([[2.,-1.],[-1.,2.]])


def powers(l):
    return [np.array(a) for a in it.product(range(l+1),repeat=4) if sum(a)==l]


def op(l,out,terms):
    """Each term is c*x^b*partial^a in (q0,q1,p0,p1)."""
    row = {tuple(a):i for i,a in enumerate(powers(out))}
    z = np.zeros((len(row),len(powers(l))))
    for j,v in enumerate(powers(l)):
        for c,b,a in terms:
            w = v.copy()
            for k in a:
                c *= w[k]
                w[k] -= 1
            if c:
                for k in b:
                    w[k] += 1
                z[row[tuple(w)],j] += c
    return z


def moments(e,count):
    u,w = np.polynomial.hermite_e.hermegauss(count)
    nodes = np.array(np.meshgrid(u,u)).reshape(2,-1)
    q = np.linalg.cholesky(np.linalg.inv(K0))@nodes
    wt = np.outer(w,w).ravel()*np.exp(-e*(q**4).sum(0)/4)
    wt /= wt.sum()
    t = np.arange(13)[:,None]
    pos = (q[0]**t*wt)@(q[1]**t).T
    mom = np.zeros(13)
    mom[0] = 1
    for k in range(2,13,2):
        mom[k] = (k-1)*mom[k-2]
    def gram(a,b):
        i,j,k,l = (np.array(a)[:,None]+np.array(b)[None]).transpose(2,0,1)
        return pos[i,j]*mom[k]*mom[l]
    def lower(l):
        low = sum((powers(k) for k in range(0,l,2)),[])
        return -np.linalg.solve(gram(low,low),gram(low,powers(l)))[-len(powers(l-2)):]
    return lower


def static(e,count):
    var = .5*np.ones(2)
    for _ in range(100):
        kh = K0+3*e*np.diag(var)
        g = np.linalg.inv(kh)
        if np.max(abs(np.diag(g)-var)) < 1e-15:
            break
        var = np.diag(g)
    else:
        raise ValueError("Hartree iteration")
    def drift(k):
        return op(4,4,[(1.,[i+2],[i]) for i in range(2)]
                  +[(-1.,[i+2],[i+2]) for i in range(2)]
                  +[(-k[i,j],[j],[i+2]) for i,j in np.ndindex(2,2)])
    def rise(l):
        return op(l,l+2,[(-1.,[i]*3,[i+2]) for i in range(2)])
    def shift(l):
        return op(l,l-2,[(g[i,j]*g[i,k]*g[i,h],[i],[j,k,h])
                          for i,j,k,h in np.ndindex(2,2,2,2)])
    pair = op(4,4,[(-3*g[i,j],[i,i],[j,i+2]) for i,j in np.ndindex(2,2)])
    lo = moments(e,count)
    exact = drift(K0)+e*(rise(2)@lo(4)-lo(6)@rise(4))
    linear = drift(kh)+e*pair
    second = linear+e**2*(rise(2)@shift(4)-shift(6)@rise(4))
    return dict(epsilon=e,points=count,linear=float(np.linalg.norm(exact-linear)),
                second=float(np.linalg.norm(exact-second)))


def exchange():
    # Compare a literal six-slot sum to (2167) on complex pure fourth powers.
    rng = np.random.default_rng(8801)
    def vec():
        v = rng.normal(size=4)+1j*rng.normal(size=4)
        return v/np.linalg.norm(v)
    f,z = vec(),vec()
    z = z.conj()
    eig,v = np.linalg.eigh(K0)
    root = (v*np.sqrt(eig))@v.T
    a = np.vstack([np.linalg.inv(root),np.zeros((2,2))])
    b = np.eye(4)[:,2:]
    u = expm(.43*np.block([[np.zeros((2,2)),-root],[root,-np.eye(2)]]))
    new,old = u@a,u@f
    direct = np.zeros(4,complex)
    # The triple has a uniformly chosen subset of the six outputs.
    # Positive return is -D_down U R. Read slots 0,1,2 and send back b.
    for i,h in np.ndindex(2,2):
        for slots in it.combinations(range(6),3):
            legs = [new[:,i] if k in slots else old for k in range(6)]
            val = 4*6*5*4/20*(b[:,i]@f)*(z@b[:,h])
            for k,w in enumerate(legs):
                val *= (a[:,h] if k<3 else z)@w
            direct[sum(k<3 for k in slots)] += val
    same = cross = 0j
    for i,h in np.ndindex(2,2):
        c = a[:,h]@new[:,i]
        common = (b[:,i]@f)*(z@b[:,h])
        same += 4*6*c**3*common*(z@old)**3
        cross += 6*2*18*c**2*common*(a[:,h]@old)*(z@new[:,i])*(z@old)**2
    assert np.allclose([cross,same],direct[2:],atol=1e-13,rtol=1e-13)
    return dict(seed=8801,time=.43,absolute_by_new=[float(abs(v)) for v in direct])


def kinetic(n,step):
    # (509), probability Fourier normalization. Integrate the real part.
    angle = np.arange(n)*2*np.pi/n
    c = np.cos(angle)
    o = np.sqrt(7-2*(c[:,None,None]+c[None,:,None]+c))
    v = np.sin(angle)[:,None,None]/o
    fs = [np.ones_like(o),1/o,v]
    norm = np.array([np.mean(f*f) for f in fs])
    def ft(x):
        return np.fft.fftn(x,norm='forward')
    def instant(t):
        co,si = 2*np.cos(t*o),2j*np.sin(t*o)
        a = ft(co/o**2)
        out = []
        for i,f in enumerate(fs):
            b = ft((co if i==2 else si)*f/o)
            d = ft(co*f*f)
            out.append([4*np.sum(a**3*d).real,12*np.sum((a*b)**2).real])
        return np.array(out)*(24/256)/norm[:,None]
    if n == 3:
        # Independent direct sum over three free momenta and all 16 signs.
        xyz = np.indices((n,)*3).reshape(3,-1).T
        abc = np.indices((len(xyz),)*3).reshape(3,-1).T
        last = np.ravel_multi_index((-xyz[abc].sum(axis=1)%n).T,(n,)*3)
        ids = np.column_stack([abc,last])
        w = o.ravel()[ids]
        for t in (.43,1.3):
            val = np.zeros((3,2))
            for sig in it.product((-1,1),repeat=4):
                sw = w*sig
                weight = np.cos(t*sw.sum(1))/(w.prod(1)**2)
                for i,f in enumerate(fs):
                    a = sw*f.ravel()[ids]*(sig if i==2 else 1)
                    diag = (a*a).sum(1)
                    val[i] += [np.mean(weight*diag),
                               np.mean(weight*(a.sum(1)**2-diag))]
            assert np.max(abs(val*(24/256)/norm[:,None]-instant(t))) < 1e-12
        return "3^3 momenta, all signs, two times: direct and FFT agree to 1e-12"
    rows = []
    value,end = 0.,instant(0.)
    for k in range(2,round(16/step)+1,2):
        nxt = instant(k*step)
        value = value+step/3*(end+4*instant((k-1)*step)+nxt)
        end = nxt
        if k*step in (4,8,16):
            rows.append(dict(grid=n,dt=step,T=k*step,
                             diag_cross_total=np.column_stack([value,value.sum(1)]).tolist()))
    return rows


def rounded(v):
    if isinstance(v,dict):
        return {a:rounded(b) for a,b in v.items()}
    if isinstance(v,list):
        return [rounded(b) for b in v]
    return round(v,12) if isinstance(v,float) else v


if __name__=="__main__":
    checks = [static(2.**-k,m) for m in (26,40) for k in (6,7,8,9,10)]
    assert max(abs(a['second']-b['second']) for a,b in zip(checks,checks[5:]))<1e-11
    assert checks[-2]['second']/checks[-1]['second']>7.5
    data = dict(static=checks,exchange=exchange(),direct=kinetic(3,.125),functions=['1','inverse omega','v1'],
                periodic=sum((kinetic(n,h) for n,h in ((24,.125),(40,.125),(40,.0625),(64,.125))),[]))
    print(json.dumps(rounded(data),indent=2))
