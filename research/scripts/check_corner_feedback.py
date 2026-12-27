"""R87. Deterministic ordered-pair tests, not an estimate of microscopic DC."""
import json
import numpy as np


def setup(n):
    # M=n, nu=g=friction=1, epsilon=1/sqrt(n). Periodize the bulk on
    # (2n,n,n) in this finite check. Solve the open layer equation separately.
    e = 1/np.sqrt(n)
    q = 2*np.pi*np.arange(n)/n
    b = 4-2*np.cos(q[:,None])-2*np.cos(q)
    # Group identical transverse eigenvalues. The partner has value 8-b.
    a, count = np.unique(np.round(b,13),return_counts=True)
    disp = 2-2*np.cos(np.pi*np.arange(2*n)/n)
    c = 0.
    for _ in range(100):
        u = ((1+a[:,None]+disp+3*e*c)**-1).mean(1)@count/n**2
        if abs(c-u)<1e-14:
            break
        c = u
    else:
        raise ValueError("bulk Hartree iteration")
    d0 = 7+3*e*c
    eye = np.eye(n+1)
    lap = np.diff(eye,axis=0)
    lap = lap.T@lap
    base = lap+(1+a)[:,None,None]*eye
    layer = np.zeros(n+1)
    for _ in range(100):
        inv = np.linalg.inv(base+np.diag(3*e*layer))
        u = count@np.diagonal(inv,axis1=1,axis2=2)/n**2
        if np.max(abs(layer-u)) < 1e-14:
            break
        layer = u
    else:
        raise ValueError("layer Hartree iteration")
    partner = abs(a[:,None]+a-8).argmin(1)
    assert np.max(abs(a+a[partner]-8))<1e-11
    h = np.arange(1,n)
    sine = np.sqrt(2/n)*np.sin(np.pi*np.outer(np.arange(n+1),h)/n)
    sine[-1] = 0
    omega = np.sqrt(d0-6+a[:,None]+disp[1:n])
    # Each column is U_D applied to one positive Dirichlet polarization.
    # q reads K_H^{-1}m. q C reads -p. Face damping drops out of this read.
    m = sine*omega[:,None,:]/np.sqrt(2)
    qp = inv@m
    minus_p_im = sine/np.sqrt(2)
    gram = m.transpose(0,2,1)@qp + np.eye(n-1)/2
    return e,d0,count,partner,omega,qp,minus_p_im,gram,sine,b,a


def test(n,data,width):
    e,d0,count,partner,omega,qp,dp,gram,sine,b,a = data
    center = 2*np.sqrt(d0)
    other = omega[partner,::-1]
    active = abs(omega+other-center)<=width/n
    # Exact doubled-grid corner output row, after projecting to ++.
    row = -active.astype(float)/(np.sqrt(2*n**3)*omega*other)
    norm = np.sqrt(count@(row**2).sum(1))
    coeff = row/norm
    norm_sq = count@np.einsum('ki,kij,kij,kj->k',coeff,gram,
                               gram[partner,::-1,::-1],coeff,optimize=True)
    assert norm_sq > 0
    def read(x,y):
        return np.einsum('k,ki,kzi,kzi->z',count,coeff,x,
                         y[partner,:,::-1],optimize=True)/n
    dp = np.broadcast_to(dp,qp.shape)
    physical = read(qp,qp)
    deriv_im = read(dp,qp)+read(qp,dp)
    # Independent check of the factor 1/2 by forming the ideal site output.
    ideal = sine/(np.sqrt(2)*omega[:,None,:])
    double = np.r_[read(ideal,ideal),read(ideal,ideal)[-2:0:-1]]
    assert abs(np.fft.fft(double,norm='ortho')[n]-norm)<2e-12
    if n == 4:
        # Reconstruct in the full real site basis. Check both q and q C
        # directly including normalization of transverse plane waves.
        idx = abs(b.ravel()[:,None]-a).argmin(1)
        y,z = np.indices((n,n)).reshape(2,-1)
        phase = np.exp(2j*np.pi*(np.outer(y,y)+np.outer(z,z))/n)/n
        mate = ((n//2-y)%n)*n+(n//2-z)%n
        def real_space(x,t):
            return np.einsum('sk,sk,ki,kzi,kzi->sz',phase,phase[:,mate],
                coeff[idx],x[idx],t[idx[mate],:,::-1],optimize=True)
        wave = ((-1.)**(y+z))[:,None]/n
        assert np.max(abs(real_space(qp,qp)-wave*physical)) < 1e-12
        full = real_space(dp,qp)+real_space(qp,dp)
        assert np.max(abs(full-wave*deriv_im)) < 1e-12
    exact = 3*n*e*(physical@deriv_im)/norm_sq
    feedback = 1.5*n*e*center*norm**2/norm_sq
    assert exact>0 and feedback>0
    return dict(width_times_n=width, n=n, active=int(count@active.sum(1)),
                open_norm_sq=float(norm_sq), physical_im=float(exact),
                feedback_im=float(feedback),
                relative_difference=float(abs(feedback/exact-1)))


def split(steps):
    """Compress to four fixed transverse labels, leaving normal slots intact."""
    from check_return_trace import slab, expm
    n = 2
    e,d0,_,_,_,_,_,_,_,_,_ = setup(n)
    g = slab(n)
    a,b = g[0,0],g[1,1]
    eye = np.eye(6)
    free = np.kron(a,eye)+np.kron(eye,b)
    wa,wb = np.sqrt(d0-4),np.sqrt(d0+4)
    assert abs(wa+wb-2*np.sqrt(d0)) <= 2/n
    def bra(h,omega):
        return np.r_[h[4,:3]/omega, -1j*np.eye(3)[1]]/np.sqrt(2)
    f = -np.kron(bra(a,wa),bra(b,wb))/(np.sqrt(2*n**3)*wa*wb)
    q = np.outer(f.conj(),f)
    # J/n, including the conjugate negative branch.
    j = 1.5j*e*2*np.sqrt(d0)*(q-q.conj())
    assert np.linalg.norm(j+j.conj().T)<1e-14 and np.max(abs(j.imag))<1e-14
    j = j.real

    # Labels (zero,corner,zero,corner). S is the first pair.
    def pair(x,i,k):
        y = np.moveaxis(x.reshape((6,)*4),(i,k),(0,1))
        z = (j@y.reshape(36,36)).reshape((6,)*4)
        return np.moveaxis(z,(0,1),(i,k)).reshape(36,36)
    def hit(x):
        return j@x + pair(x,0,3) + pair(x,2,1)
    def rhs(x):
        return free@x+x@(free+j).T+hit(x)
    x0 = np.outer(f.conj(),f)
    x0 /= np.linalg.norm(x0)
    x = x0.copy()
    dt = n/steps
    d = -np.diag(free)
    heat = 0.
    u = expm(free*n)
    v = expm((free+j)*n)
    rest = u@x0@v.T
    prediction = rest.copy()
    first = u@x0@u.T
    for k in range(steps+1):
        weight = dt/3*(1 if k in (0,steps) else 2 if k%2==0 else 4)
        heat += weight*2*np.sum((d[:,None]+d)*abs(x)**2)
        t = k*dt
        h = expm(free*(n-t))
        prediction += weight*h@hit(x)@expm((free+j)*(n-t)).T
        r = expm(free*t)
        y = r@x0@r.T
        first += weight*h@(hit(y)+y@j.T)@h.T
        if k < steps:
            k1 = dt*rhs(x)
            k2 = dt*rhs(x+k1/2)
            k3 = dt*rhs(x+k2/2)
            k4 = dt*rhs(x+k3)
            x += (k1+2*k2+2*k3+k4)/6
    return dict(steps=steps,duhamel_error=float(np.linalg.norm(prediction-x)),
                energy_error=float(abs(np.linalg.norm(x)**2+heat-1)),
                omit_hit=float(np.linalg.norm(rest-x)),
                first_order_error=float(np.linalg.norm(first-x)))


if __name__ == "__main__":
    rows = []
    for n in (4,8,16,32,48,64):
        data = setup(n)
        rows += [test(n,data,h) for h in (1.,2.)]
    rows = [{k:round(v,9) for k,v in r.items()} for r in rows]
    runs = [split(m) for m in (64,128,256)]
    for key in ("duhamel_error","energy_error"):
        assert runs[-1][key] < runs[0][key]/100
    assert runs[-1]["first_order_error"] > 10*runs[-1]["duhamel_error"]
    runs = [{k:round(v,12) for k,v in r.items()} for r in runs]
    print(json.dumps(dict(split_model="n=2, four fixed transverse labels, t=n, RK4 and Simpson",
                          split=runs,model="Ordered ++ corner pair, unit slab M=n, n eps^2=1",
                          bulk_grid="2n,n,n", comparison="Imaginary diagonal, per open norm squared",
                          rows=rows),indent=2))
