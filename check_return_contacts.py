"""Independent finite checks of (149) and the path-space inequality in (166).

The first integrates the actual nonlinear equilibrium on a 3 x 2 x 2 slab.
The second tests the harmonic covariance inequality, including bath noise.
No Monte Carlo sampling, kinetic equation or nonlinear time fit is used.
"""
import json
import numpy as np
from check_crossed_clock import step_matrix


def matrices(n):
    m=n
    size=(n+1)*m*m
    sites=np.arange(size).reshape(n+1,m,m)
    K=np.eye(size)
    for axis in range(3):
        a,b=sites,np.roll(sites,-1,axis=axis)
        if axis==0:
            a,b=a[:-1],b[:-1]
        # Keep both periodic bonds when m=2.
        for i,j in zip(a.ravel(),b.ravel()):
            K[i,i]+=1
            K[j,j]+=1
            K[i,j]-=1
            K[j,i]-=1
    eps=np.sqrt(0.125/n)
    c=np.ones(size)
    for _ in range(100):
        KH=K+np.diag(3*eps*c)
        G=np.linalg.inv(KH)
        if np.max(abs(c-G.diagonal()))<1.e-14:
            break
        c=G.diagonal()
    else:
        raise RuntimeError("mass iteration")
    return eps,KH,G


def equilibrium(order):
    eps,KH,G=matrices(2)
    z,w=np.polynomial.hermite.hermgauss(order)
    x=z/np.sqrt(2)
    # Quadrature base exp(-2 q^2). The constant Jacobian cancels.
    single=w*np.exp(1.5*x**2-eps*x**4/4)
    coords=np.ix_(x,x,x,x)
    weight=np.ones((order,)*4)
    for axis in range(4):
        shape=[1]*4
        shape[axis]=order
        weight*=single.reshape(shape)
    for a,b in [(0,1),(2,3),(0,2),(1,3)]:
        weight*=np.exp(-(coords[a]-coords[b])**2)
    link=np.exp(-0.5*(x[:,None]-x[None,:])**2)

    def propagate(A):
        for _ in range(4):
            A=np.tensordot(A,link,axes=([0],[0]))
        return A

    u=propagate(weight)
    mid=weight*u
    end=weight*propagate(mid)
    partition=end.sum()

    def read(A):
        return np.array([np.sum(A*c)/partition for c in coords])

    def rows(power):
        insert=coords[0]**power
        left=propagate(weight*insert)
        a=np.r_[read(end*insert),read(left*mid),
                read(weight*propagate(left*weight))]
        cross=read(weight*propagate(mid*insert))
        b=np.r_[cross,read(mid*u*insert),cross]
        out=np.empty((12,12))
        for layer,row in enumerate([a,b,a.reshape(3,4)[::-1].ravel()]):
            for j in range(4):
                out[4*layer+j]=row.reshape(3,4)[:,np.arange(4)^j].ravel()
        return out

    cov=rows(1)
    measured=rows(3)-3*cov.diagonal()[:,None]*cov
    delta=cov-G
    D=np.diag(delta.diagonal())
    J=-KH@delta@KH/eps-3*D
    predicted=J@G-3*D@delta
    return dict(order=order,epsilon=float(eps),
                covariance_symmetry=float(np.max(abs(cov-cov.T))),
                covariance_diagonal=cov.diagonal()[[0,4]].tolist(),
                fourth_cumulant_diagonal=measured.diagonal()[[0,4]].tolist(),
                max_residual=float(np.max(abs(measured-predicted))),
                max_residual_omitting_last_term=float(np.max(abs(measured-J@G))))


def moving(n,dt):
    _,K,G=matrices(n)
    size=len(K)
    I=np.eye(size)
    O=np.zeros_like(K)
    gamma=np.diag(np.r_[np.ones(n*n),np.zeros((n-1)*n*n),np.ones(n*n)])
    drift=np.block([[O,I],[-K,-gamma]])
    cov=np.block([[G,O],[O,I]])
    E=step_matrix(drift[None],dt)[0]
    v=np.zeros(2*size)
    v[size+n*n+1]=1
    times=np.arange(round(3*n/dt)+1)
    row=np.eye(2*size)[:size]
    rows=[]
    locations=[]
    lags=[]
    for _ in times:
        site=int(np.argmax(abs(row@v)))
        locations.append(site)
        rows.append(row[site].copy())
        lags.append(row[:,:size]@G)
        row=row@E
    R=np.asarray(rows)
    i=np.asarray(locations)
    a,b=np.maximum.outer(times,times),np.minimum.outer(times,times)
    path=dt*np.asarray(lags)[a-b,i[a],i[b]]
    projected=dt*R@cov@R.T
    psd=float(np.linalg.eigvalsh(path-projected)[0])
    proj=float(np.linalg.eigvalsh(projected)[-1])
    schur=float(np.max(np.sum(abs(path),axis=1)))
    lhs=float(dt*np.sum(abs(R@v)**2))
    assert psd > -1.e-11 and lhs <= proj+1.e-11 and proj <= schur+1.e-11
    return dict(n=n,M=n,dt=dt,steps=len(times),distinct_sites=len(set(locations)),
                displacement_square_sum=lhs,projected_top=proj,
                path_schur=schur,min_noise_gram=psd)


if __name__=='__main__':
    eq=[equilibrium(k) for k in (12,18,24,30)]
    assert eq[-1]['max_residual']<1.e-7
    print(json.dumps(dict(equilibrium=eq,moving=[moving(n,dt)
                    for n in (3,4) for dt in (0.25,0.125)]),indent=2))
