"""Independent finite algebra and face-action diagnostics for (43).

Unit parameters. The cube check compares unsymmetrized position Wick
contractions with the four-leg coefficient, before time integration.
The slab check solves the exact harmonic face Lyapunov equation in one
transverse channel. Neither check simulates the nonlinear chain.
"""
import itertools
import json
import numpy as np


def branches(k, omega, phase, x):
    velocity = np.sin(k) / omega
    sine = np.abs(np.sin(k))
    base = (1-np.cos(k))**2
    R = (base + (omega-sine)**2) / (base + (omega+sine)**2)
    speed = np.where(sine > 1e-12, np.abs(velocity), 1.)
    distance = np.where(velocity > 0, 1-x, x)
    eta = np.where(velocity > 0, -1., 1.)
    return np.where(sine > 1e-12, eta*(1-R)*np.exp(1j*phase*distance/speed)
                    / (2*(1+R*np.exp(1j*phase/speed))), 0.)


def wick():
    m, t, x, phase = 3, 1.37, 0.39, 0.43
    indices = np.array(list(itertools.product(range(m), repeat=3)))
    k = 2*np.pi*indices/m
    omega = np.sqrt(1 + 2*np.sum(1-np.cos(k), axis=1))
    f = np.array([branches(s*k[:, 0], omega, phase, x) for s in (1, -1)])
    # Bare two-time covariance and physical Y,Z rows, with no leg symmetrization.
    cos, sin = np.cos(t*omega), np.sin(t*omega)
    C = np.array([[cos/omega**2, sin/omega], [-sin/omega, cos]])
    Y = np.array([-0.5j*omega*(f[0]-f[1]), (f[0]+f[1])/2])
    opposite = (-indices[:, 0] % m)*m*m + (-indices[:, 1] % m)*m + (-indices[:, 2] % m)
    Z = Y[:, opposite] * np.array([[1], [-1]])
    real_space = lambda a: np.fft.ifftn(a.reshape(m,m,m))
    H = real_space(C[0,0])
    YZ = real_space(np.einsum('ak,abk,bk->k', Y, C, Z))
    qZ = real_space(np.sum(C[0]*Z, axis=0))
    Yq = real_space(np.sum(Y*C[:,0], axis=0))
    position = np.sum(6*H**3*YZ + 18*H**2*qZ*Yq)

    triples = np.indices((m**3,)*3).reshape(3,-1)
    fourth = (-indices[triples].sum(axis=0)) % m
    legs = np.vstack((triples, fourth @ np.array([m*m,m,1])))
    frequencies = omega[legs]
    spectral = 0j
    for ss in itertools.product((1,-1), repeat=4):
        signs = np.array(ss)[:,None]
        signed = signs * frequencies
        left = (signed * f[(1-signs)//2,legs]).sum(axis=0)
        right = (signed * f[(1+signs)//2,legs]).sum(axis=0)
        spectral -= 3/32 * np.mean(np.exp(-1j*t*signed.sum(axis=0))*left*right
                                   / np.prod(frequencies**2,axis=0))
    assert abs(spectral-position) < 1e-13 and abs(position) > 1e-8
    return dict(m=m, t=t, x=x, phase=phase, position=[position.real,position.imag],
                spectral=[spectral.real,spectral.imag], difference=abs(position-spectral))


def slab(n):
    eps = np.sqrt(0.125/n)
    # Solve the full transverse Hartree variance using the normal eigenbasis.
    layers = n+1
    d = 2-2*np.cos(2*np.pi*np.arange(n)/n)
    shifts = (d[:,None]+d).ravel()
    K = np.diag(np.r_[2.,np.full(n-1,3.),2.]) - np.eye(layers,k=1) - np.eye(layers,k=-1)
    c = np.ones(layers)
    for _ in range(64):
        eig, U = np.linalg.eigh(K + np.diag(3*eps*c))
        new = (U**2) @ np.mean(1/(eig[:,None]+shifts),axis=1)
        if np.max(abs(c-new)) < 1e-13:
            break
        c = new
    else:
        raise RuntimeError("Hartree iteration")
    root = (U*np.sqrt(eig)) @ U.T
    damping = np.diag(np.r_[1.,np.zeros(n-1),1.])
    drift = np.block([[np.zeros_like(root),root],[-root,-damping]])
    source = np.zeros_like(drift)
    source[layers,layers], source[-1,-1] = 1., -1.
    phase, carrier, x = 0.43, 1.0, 0.39
    xi = phase/n
    lam, V = np.linalg.eig(drift)
    inv = np.linalg.inv(V)
    modal = -(V.conj().T @ source @ V)/(lam.conj()[:,None]+lam+1j*xi)
    L = inv.conj().T @ modal @ inv
    residual = np.linalg.norm(drift.T@L + L@drift + 1j*xi*L + source)
    assert residual < 1e-8
    r = np.arange(layers)-x*n
    width = 0.3*n**0.75
    g = np.exp(-0.5*(r/width)**2+1j*carrier*r)
    packet = np.r_[g,-1j*g]/(np.sqrt(2)*np.linalg.norm(g))
    omega = np.sqrt(1+2*(1-np.cos(carrier)))
    predicted = complex(branches(carrier,omega,phase,x))
    return dict(n=n, phase=phase, k=[carrier,0,0], x=x, width=width,
                target=[predicted.real,predicted.imag], lyapunov_residual=residual,
                action_error=np.linalg.norm(L@packet-predicted*packet))


if __name__ == '__main__':
    print(json.dumps(dict(cube=wick(), slab=[slab(n) for n in (32,64,128,192)]),indent=2))
