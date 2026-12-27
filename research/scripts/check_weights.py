"""Check the transverse phase, including cancellation by long normal displacements.
These are Fourier calculations on the frozen operator, not microscopic DC data.
"""
import json
import numpy as np


def roots(d, p, beta, sign):
    v = sign*np.sqrt(d-p*p+np.sqrt(beta*beta-4*p*p*d))
    w = ((p+1j*v)**2+d)/beta
    return w, v


def phases(M, R, p, beta, sign):
    k = np.arange(M)*(2*np.pi/M)
    c = 4*np.sin(k/2)**2
    d = (3+c[:,None]+c[None,:])/R
    w, v = roots(d,p,beta,sign)
    w0, v0 = roots(0,p,beta,sign)
    vp = (1-2*p*p/beta)/(2*v0)
    up = ((1+2j*(p+1j*v0)*vp)/(beta*w0)).imag
    # Subtract the constant phase. Rationalize both differences near d=0.
    dv = d*(1-4*p*p/(np.sqrt(beta*beta-4*p*p*d)+beta))/(v+v0)
    dw = (d+1j*dv*(2*p+1j*(v+v0)))/beta
    du = np.angle(1+dw/w0)
    err = max(float(np.max(abs(abs(w)-1))),float(np.max(abs(v-v0-dv))),
              float(np.max(abs(w-w0-dw))))
    assert err < 3.e-14
    rows = []
    for rate in (4,16,64,128):
        a = rate*R
        trial = []
        for kind,b in [('fixed',0),('block',R),('cancel',round(-a*vp/up))]:
            z = np.exp(1j*(a*dv+b*du))
            F = np.fft.ifft2(z)
            y = np.unravel_index(np.argmax(abs(F)),F.shape)
            # Direct Fourier sum at the maximizer, with signed representatives.
            u,t = [(int(i)+M//2)%M-M//2 for i in y]
            direct = np.exp(1j*u*k)@z@np.exp(1j*t*k)/(M*M)
            assert abs(direct-F[y]) < 3.e-13
            trial.append(dict(kind=kind,b=int(b),maximum=float(abs(F[y])),
                              scaled=float(abs(F[y])*(1+rate)**(2/3))))
        rows.append(dict(rate=rate,tests=trial))
    return dict(M=M,R=R,p=p,beta=beta,sign=sign,root_error=err,rows=rows)


if __name__ == '__main__':
    # Use two transverse grids for the same phase, then hold out the other root.
    runs = [phases(m,65536,.10,1.20,1) for m in (512,1024)]
    runs.append(phases(768,131072,-.073,1.35,-1))
    change = max(abs(i['maximum']-j['maximum'])
                 for a,b in zip(runs[0]['rows'],runs[1]['rows'])
                 for i,j in zip(a['tests'],b['tests']))
    assert change < 1.e-10
    print(json.dumps(dict(grid_change=change,runs=runs),indent=2))
