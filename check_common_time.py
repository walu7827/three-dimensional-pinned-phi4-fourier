"""Factorized four-leg checks and finite Gibbs parity checks. Requires NumPy."""
import json
import numpy as np
from check_return_flux import slab_matrices
from grade_hermite import assemble


def norm_sum(rows):
    # Never create a tensor with (2N)^4 entries.
    value = sum(a.conjugate()*b*np.prod([np.vdot(x,y) for x,y in zip(xs,ys)])
                for a,xs in rows for b,ys in rows)
    assert abs(value.imag)<1.e-10 and value.real>-1.e-10
    return np.sqrt(max(0.,value.real))


def packet(N, transverse, detuned):
    # Auxiliary transverse block, with a small position-dependent mass shift.
    idx = np.arange(N)
    diag = 3+transverse
    end = (idx==0)|(idx==N-1)
    K = np.diag(diag-end.astype(float)+(1.+.2*end)/np.sqrt(N))
    K -= np.eye(N,k=1)+np.eye(N,k=-1)
    w,V = np.linalg.eigh(K)
    root = (V*np.sqrt(w))@V.T
    L = np.block([[np.zeros_like(K),-root],[root,-np.diag(end.astype(float))]])
    lam,U = np.linalg.eig(L)
    assert max(lam.real)<1.e-10
    angle = 2*np.pi*np.fft.fftfreq(N)
    omega = np.sqrt(diag-2*np.cos(angle))
    modes = [N//8,N//4,N//8,N//4 if not detuned else N//8]
    signs = [1,1,-1,-1]
    columns = []
    for k,s in zip(modes,signs):
        q = np.exp(2j*np.pi*k*idx/N)*np.sin(np.pi*(idx+.5)/N)**2
        q /= np.linalg.norm(q)*np.sqrt(2.)
        columns.append(np.r_[q,-1j*s*q])
    C = np.linalg.solve(U,np.array(columns).T)

    def forward(t):
        assert t>=0
        return list((U@(np.exp(lam*t)[:,None]*C)).T)

    def periodic(i,t):
        q = np.fft.ifft(np.exp(1j*signs[i]*omega*t)*np.fft.fft(columns[i][:N]))
        return np.r_[q,-1j*signs[i]*q]

    def change(xs,i,x):
        return xs[:i]+[x]+xs[i+1:]

    H = 1.6
    common = forward(H)
    terms,wrong,ref = [],[],[]
    # Plane-wave prediction and a finite Duhamel error bound, also off resonance.
    freq = np.array([s*omega[k] for s,k in zip(signs,modes)])
    open_err = np.array([np.linalg.norm(L@x-1j*f*x) for f,x in zip(freq,columns)])
    per_err = np.array([np.linalg.norm((s*omega-f)*np.fft.fft(x[:N]))*np.sqrt(2/N)
                        for s,f,x in zip(signs,freq,columns)])
    amplitude = 0j
    bound = 0.
    for a,t in [(.7,-1.4),(.3,.7)]:
        amplitude += a*np.exp(1j*freq*t).sum()
        shifted = forward(H+t)
        for i in range(4):
            bound += abs(a)*(H*open_err.sum()+t*open_err[i]+abs(t)*per_err[i])
            terms.append((a,change(common,i,shifted[i])))
            wrong.append((a,change(columns,i,shifted[i])))
            ref.append((-a,change(columns,i,periodic(i,t))))
    residual = norm_sum([(1.,change(columns,i,L@x)) for i,x in enumerate(columns)])
    prediction = abs(amplitude*(np.exp(1j*H*freq.sum())-1))
    assert abs(norm_sum(terms+ref)-prediction)<=bound+1.e-9
    return dict(prediction=float(prediction),bound=float(bound),N=N, transverse=transverse, detuned=detuned,
                total_generator=float(residual),shared=float(norm_sum(terms+ref)),
                single=float(norm_sum(wrong+ref)))


def parity(layers,top,order):
    # A finite compression used only as a test of signs and simultaneous sums.
    T,b,theta,_,grades = slab_matrices(layers,top,order,assemble=assemble)
    K = (layers-1)*T
    B = np.sqrt(layers-1)*b
    S = (K+K.T)/2
    # Use sqrt(S) for the face factor, so the induced reflection is theta.
    X = np.zeros_like(S)
    for sign in (1,-1):
        ix = np.ix_(theta==sign,theta==sign)
        d,V = np.linalg.eigh(S[ix])
        assert min(d)>-1.e-9
        X[ix] = (V*np.sqrt(np.where(d>1.e-10,d,0.)))@V.T
    h = np.linalg.lstsq(X,B,rcond=1.e-10)[0]
    Y = np.linalg.solve(K,X.T)
    inv = theta[:,None]*(2*X@Y-np.eye(len(K)))
    errs = [np.linalg.norm(inv-inv.T),np.linalg.norm(inv@inv-np.eye(len(K))),
            np.linalg.norm(X@h-B),abs(h@h-.5)]
    p = np.zeros_like(B)
    m = sum(grades==2)
    p[:m] = np.linalg.solve(K[:m,:m],B[:m])
    w = K@p-B
    e = theta*(X@p)
    total = kept = 0.
    threshold = .3
    split = []
    ev,Q = np.linalg.eigh((inv+inv.T)/2)
    for sign in (1,-1):
        V = Q[:,ev*sign>0]
        _,s,Vt = np.linalg.svd((Y@V)[grades==4],full_matrices=True)
        V = V@Vt.T
        s = np.pad(s,(0,V.shape[1]-len(s)))
        z = (Y@V).T@w
        coeff = V.T@h
        errs.extend([np.linalg.norm(V.T@e-(coeff if sign==1 else 0.)-sign*z),
                     max(0.,np.linalg.norm(z[s<=threshold])-threshold*np.linalg.norm(w))])
        value = sign*coeff@z
        total += value
        kept += sign*coeff[s>threshold]@z[s>threshold]
        split.append(dict(sign=sign,value=float(value),above=int(sum(s>threshold))))
    gap = B@(p-np.linalg.solve(K,B))
    errs.extend([abs(gap-total),max(0.,abs(gap-kept)-np.sqrt(2)*np.linalg.norm(h)*threshold*np.linalg.norm(w))])
    assert max(errs)<1.e-8
    return dict(layers=layers,top=top,order=order,gap=float(gap),
                threshold=threshold,kept=float(kept),split=split,max_error=float(max(errs)))


if __name__=='__main__':
    packets = [packet(N,m,r) for r in (False,True) for m in (0,4) for N in (64,128,256)]
    for j in (0,3):
        a,b,c = packets[j:j+3]
        assert c['shared']<b['shared']<a['shared']<c['single']
    holdout = [packet(192,2,r) for r in (False,True)]
    tests = [parity(n,d,m) for n,d in [(2,8),(3,6)] for m in (96,128)]
    changes = [abs(tests[j][k]-tests[j+1][k]) for j in (0,2) for k in ('gap','kept')]
    assert max(changes)<1.e-9
    print(json.dumps(dict(packets=packets,holdout=holdout,tests=tests,max_change=max(changes)),indent=2))
