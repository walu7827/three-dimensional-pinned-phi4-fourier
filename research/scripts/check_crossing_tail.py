"""Independent checks of the boundary and volume readings on finite velocity grids.
The Gaussian energy mollifier and the finite grids are only algebra checks.
"""
import json
import numpy as np


def exponential(X):
    # Small Taylor step followed by exact matrix composition up to roundoff.
    m = max(0, int(np.ceil(np.log2(max(1., 4*np.linalg.norm(X,np.inf))))))
    Y = X/(2.**m)
    E = term = np.eye(len(Y))
    for j in range(1,21):
        term = term @ Y/j
        E = E+term
    for _ in range(m):
        E = E @ E
    return E


def velocities(shape, width):
    grid = np.indices(shape).reshape(3,-1).T
    angles = (grid+[.5,0,0])*(2*np.pi/np.array(shape))
    omega = np.sqrt(7-2*np.cos(angles).sum(1))
    c,s = np.cos(angles[:,0]),np.sin(angles[:,0])
    v = s/omega
    R = ((1-c)**2+(omega-abs(s))**2)/((1-c)**2+(omega+abs(s))**2)
    h = np.sign(v)*(1-R)/(2*(1+R))
    mirror = grid.copy()
    mirror[:,0] = shape[0]-1-grid[:,0]
    mirror = np.ravel_multi_index(mirror.T,shape)
    m = len(v)
    A = np.zeros((m,m))
    j,k = np.indices((m,m)).reshape(2,-1)
    for i in range(m):
        l = np.ravel_multi_index(((grid[i]+grid[j]-grid[k])%shape).T,shape)
        ix = np.stack([np.full_like(j,i),j,k,l])
        w = omega[ix]
        leg = w*np.array([1,1,-1,-1])[:,None]
        mass = np.exp(-.5*(leg.sum(0)/width)**2)/(width*np.sqrt(2*np.pi))
        mass *= 9*np.pi/(16*m*m*np.prod(w*w,axis=0))
        for a in range(4):
            for b in range(4):
                A += np.bincount(m*ix[a]+ix[b],mass*leg[a]*leg[b],
                                 minlength=m*m).reshape(m,m)
    assert np.max(abs(A-A.T)) < 1e-12
    assert np.max(abs(A-A[mirror][:,mirror])) < 1e-12
    return v,R,h,mirror,A


def solve_case(model, ell, alpha):
    v,R,h,mirror,A = model
    m = len(v)
    I = np.eye(m)
    pos,neg = v>0,v<0
    b = A @ h
    # In one augmented system propagate H, R_alpha h, R_alpha b,
    # with inhomogeneous boundary data only for the first problem.
    Z = np.zeros((2*m+2,2*m+2))
    Z[:m,:m] = -(A+alpha*I)/v[:,None]
    Z[:m,m:m+2] = np.column_stack([h,b])/v[:,None]
    Z[m+2:,:m] = I
    E = exponential(ell*Z)
    face = I-R[:,None]*I[mirror]
    L = face.copy()
    L[neg] = face[neg] @ E[:m,:m]
    B = np.zeros((m,3))
    B[:,0] = .5*np.sign(v)*(1-R)
    B[neg,1:] = -face[neg] @ E[:m,m:m+2]
    y0 = np.linalg.solve(L,B)
    end = E @ np.vstack([y0,[[0.,1.,0.],[0.,0.,1.]],np.zeros((m,3))])
    y1,integral = end[:m],end[m+2:]
    # Read both faces on outgoing directions, using the original flux weights.
    G = (.5*np.sum(-v[neg]*(1-R[neg])*(.5-y0[neg,0]))-
         .5*np.sum(v[pos]*(1-R[pos])*(-.5-y1[pos,0])))/m
    free = np.mean(v*h)
    direct = ell*np.mean(h*b)
    boundary = (free-G-2*alpha*(h@integral[:,0])/m
                +alpha*ell*np.mean(h*h)-alpha**2*(h@integral[:,1])/m)
    volume = direct-b@integral[:,2]/m
    error = abs(volume-boundary)
    assert error < 3e-10 and volume >= -3e-10
    if alpha == 0:
        assert 0 < volume <= free*direct/(free+direct)+3e-10
    return {key:float(val) for key,val in dict(ell=ell,alpha=alpha,
            free=free,direct=direct,conductance=G,boundary=boundary,
            volume=volume,error=error).items()}


if __name__ == '__main__':
    out = []
    for shape in [(4,4,4),(6,4,4)]:
        for width in [.25,.12]:
            model = velocities(shape,width)
            out.append(dict(shape=shape,width=width,
                            cases=[solve_case(model,L,a) for L in (1.,6.,12.)
                                   for a in (0.,.01,.07)]))
    print(json.dumps(out,indent=2))
