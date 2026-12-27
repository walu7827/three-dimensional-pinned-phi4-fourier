"""Gaussian slab endpoint tests and one slow OU test. No nonlinear trajectory fit."""
import json
import math
import numpy as np
from check_crossing_tail import exponential as exp


def sector(n, mass, T, order, *, diagnostic=False):
    # Physical clock t=n*T, one real transverse mode.
    N = n+1
    t = n*T
    d = np.diff(np.eye(N), axis=0)
    lam, V = np.linalg.eigh(mass*np.eye(N)+d.T@d)
    root = (V*np.sqrt(lam))@V.T
    bath = np.diag([1]+[0]*(N-2)+[1])
    A = np.block([[0*root,root],[-root,-bath]])
    p = np.eye(2*N)[N:]
    L,R = np.outer(p[0],p[0]),np.outer(p[-1],p[-1])
    B = (L-R)/2
    # u(x) = x'Ux-tr U. Solve A'U+UA=-B.
    eye = np.eye(2*N)
    K = -np.kron(A.T,eye)-np.kron(eye,A.T)
    U = np.linalg.solve(K,B.ravel()).reshape(B.shape)
    G = .5-2*np.trace(B@U)
    P = exp(t*A)
    C = np.block([[eye,P.T],[P,eye]])
    inv = np.linalg.inv(C)
    assert np.linalg.eigvalsh(C).min()>1.e-7
    # For the two-endpoint Gaussian column Z, compute E[m ZZ'] and E[e ZZ'].
    cm = np.zeros_like(C)
    ce = np.zeros_like(C)
    tri = 0.
    nodes, weights = np.polynomial.legendre.leggauss(order)
    for s,w in zip((nodes+1)*t/2,weights*t/2):
        J,F = exp(s*A),exp((t-s)*A)
        H = np.vstack([J.T,F])  # Cov(Z,X_s)
        D = np.vstack([0*eye,F])  # diffusion direction at end
        ce += 2*w*(H@B@H.T)
        Q = H@B@D.T
        cm += 2*w*(Q+Q.T)
        tri += 2*w*(1-s/t)*np.trace(B@J@B@J.T)
    cm /= np.sqrt(2*t)
    ce /= np.sqrt(2*t)
    cq = cm-ce
    def norm2(c):
        return .5*np.trace(inv@c@inv@c)
    # Conditional expectation is exactly a centered quadratic of Z.
    v = .5-tri
    lo,up = v-norm2(cq),v+norm2(ce)
    gap = -np.trace(U@(cm[2*N:,2*N:]-cm[:2*N,:2*N]))/np.sqrt(2*t)
    err = max(abs(G-v-gap),abs(up-lo-norm2(cm)),lo-G,G-up,-lo,up-.5)
    if diagnostic:
        return err
    assert err<3.e-8
    return np.array([G,v,lo,up,norm2(cm),gap,err])


def slab(n,T):
    vals = []
    errs = []
    for order in (224,288):
        m = np.array([sector(n,a,T,order) for a in (1,4,7)])
        vals.append(np.array([1,4,4])@m/9)
        errs.append(m[:,-1].max())
    diff = np.max(np.abs(vals[0]-vals[1]))
    assert diff<2.e-8
    G,V,lo,up,predict,gap,_ = vals[1]
    return dict(n=n,T=T,G=G,V=V,lower=lo,upper=up,predict=predict,gap=gap,
                largest_identity_error=max(errs),quadrature_change=diff)


def slow(h):
    # Unit time, h is the OU decay rate. lambda=h^(1/4).
    lam = h**.25
    mean = lam**2/(4*h)
    j = np.arange(max(256,math.ceil(mean+16*math.sqrt(mean)+64)))
    logfac = np.array([math.lgamma(int(k)+1) for k in j])
    w = np.exp(-mean+j*np.log(mean)-logfac)
    H = np.zeros_like(w)
    x = h*j[1:]
    H[1:] = .5*(1+np.expm1(-x)/x)
    band = (H>=lam**2/32)&(H<=lam**2/8)
    # E[m He_j(Y0) He_l(Y1)] is zero unless l=j+1.
    # The two Hermite phase coefficients are i^j sqrt(w_j).
    rho = np.exp(-h)
    cov = -np.expm1(-h)/np.sqrt(h)
    pair = cov*np.sqrt((j[:-1]+1)*w[:-1]*w[1:])*rho**j[:-1]/lam
    cross = pair[band[:-1]&band[1:]].sum()
    V = -np.expm1(-h)/(2*h)
    exact = V*np.exp(-lam**2*V/2)
    assert abs(w.sum()-1)<1.e-9 and abs(pair.sum()-exact)<1.e-9
    return dict(rate=h,phase=lam,mean_order=mean,V=V,mass=w[band].sum(),
                signed_band=cross,signed_full=pair.sum(),exact=exact)


def face(seed, top):
    # Two face momenta and one spectator degree. n=7, M=1.
    n=7
    rng=np.random.default_rng(seed)
    r=np.arange(top+1)
    count=r[:,None,None]+r[None,:,None]
    degree=count+r[None,None,:]
    a,b=[np.where((degree<=top)&(degree%2==0),
                  rng.normal(size=degree.shape),0.)*np.where(count, .01, 1.)
         for _ in range(2)]
    diff=np.diag(np.sqrt(r[1:]),1)
    m=(diff+diff.T)@diff
    def read(x):
        return np.sqrt(n)*.5*(np.einsum('ij,jkl->ikl',m,x)
                              -np.einsum('ij,kjl->kil',m,x))
    def D(x):
        return (x[2,0]-x[0,2])/np.sqrt(2.)
    def norm_grad(x):
        return np.sqrt(n*np.sum(count*x*x))
    def skew(x,y):
        return np.sum(x*read(y)-y*read(x))
    full=skew(a,b)
    pair=sum(skew(a*(degree==j),b*(degree==j+2))+
             skew(a*(degree==j+2),b*(degree==j)) for j in range(top))
    diag=sum(abs(skew(a*(degree==j),b*(degree==j))) for j in range(top+1))
    low=np.sqrt(n)*(a[0,0]@D(b)-b[0,0]@D(a))
    err=max(abs(full-pair),diag,abs(low-np.sum((count==0)*(a*read(b)-b*read(a)))))
    bound=4*norm_grad(a)*norm_grad(b)/np.sqrt(n)
    assert err<1.e-11 and abs(full-low)<=bound
    return dict(seed=seed,top=top,full=full,vacuum=low,bound=bound,error=err)


if __name__=='__main__':
    rows = [slab(n,T) for n in (2,4) for T in (2,4,8,16)]
    for a,b in zip(rows,rows[1:]):
        if a['n']==b['n']:
            assert a['lower']<=b['lower']+1.e-9 and a['upper']>=b['upper']-1.e-9
    failed = dict(n=4,T=16,order=96,largest_errors_by_mass={
        str(a):sector(4,a,16,96,diagnostic=True) for a in (4,7)})
    print(json.dumps(dict(underresolved=failed,orders=[224,288],harmonic_M3=rows,
                          face=[face(6100+j,j) for j in (4,7,12,18)],
                          slow=[slow(10.**(-j)) for j in (2,4,6,8)]),indent=2))
