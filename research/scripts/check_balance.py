"""Pointwise stress tests of (2298)-(2309) on the 3D drift and its tangent.
Prescribed states, not stationary trajectories. Only NumPy is needed.
"""
import json
import numpy as np


def lattice(n, m):
    grid = np.arange((n+1)*m*m).reshape(n+1,m,m)
    N = np.zeros((grid.size,grid.size))
    for axis in (1,2):
        for d in (-1,1):
            N[grid,np.roll(grid,d,axis=axis)] += 1
    N[grid[:-1],grid[1:]] = N[grid[1:],grid[:-1]] = 1
    c = np.zeros(grid.size)
    c[grid[[0,-1]]] = 1/3
    return N,c,1+N.sum(axis=1)-2*c*c


def U(x,y):
    t = x*x+16
    d = t*t+2*y*y
    return -np.arctan2(np.sqrt(2)*y,t)/np.sqrt(2), 2*x*y/d, -t/d


def metric(x,y,dx,dy,J):
    # Four rows at each site, and their derivatives along the full orbit.
    z = np.zeros_like(x)
    o = np.ones_like(x)
    D = (1+x*x)**2+2*y*y
    dD = 4*((1+x*x)*x*dx+y*dy)
    rows = [(x**3+x,y),(2*y,-x),(o,z),(z,o)]
    dr = [((3*x*x+1)*dx,dy),(2*dy,-dx),(z,z),(z,z)]
    block = lambda a,b: np.hstack((np.diag(a),np.diag(b)))
    L = np.vstack([block(a,b)/np.sqrt(D)[:,None] for a,b in rows])
    dL = np.vstack([block(a,b)/np.sqrt(D)[:,None] for a,b in dr])
    dL -= np.tile(dD/(2*D),4)[:,None]*L
    total = dL+L@J
    # Extreme instantaneous log norm derivatives in either time direction.
    R = np.linalg.qr(L,mode='r')
    W = np.linalg.solve(R.T,L.T@total)
    W = np.linalg.solve(R.T,W.T)
    return float(np.max(abs(np.linalg.eigvalsh((W+W.T)/2)))),total


def run(n,m,amp,seed):
    N,c,k = lattice(n,m)
    x = np.zeros_like(c)
    y = np.zeros_like(c)
    Y = np.zeros_like(c)
    if seed is None:
        x[m*m] = amp
        x[m*m+1],y[m*m+1] = 1.,.5
    else:
        rng = np.random.default_rng(seed)
        x = rng.normal(size=len(c))*amp**rng.uniform(size=len(c))
        y = rng.normal(size=len(c))*amp**rng.uniform(0,2,size=len(c))
        Y = rng.uniform(-1,1,len(c))*(c>0)
    u,ux,uy = U(x,y)
    V = y+N@u
    test = V.copy()
    for _ in range(60):
        test = V-N@U(x,test)[0]
    inverse_error = float(np.max(abs(test-y)/(1+abs(y))))
    dx = V-c*x+Y
    dV = -x**3-2*c*V-k*x+N@x
    b = Y+N@u
    # Compute the small force directly, then check against the original drift.
    d = 16*x*(x*x+16)/((x*x+16)**2+2*y*y)
    mat = np.eye(len(c))+N*uy
    small = np.linalg.solve(mat,-2*c*(N@u)+N@(d-ux*(-c*x+b)+2*uy*c*y+uy*k*x))
    F = small-k*x
    dy = -x**3-2*c*y+F
    lhs = mat@dy+N@(ux*dx)
    drift_error = float(np.max(abs(lhs-dV)/(1+abs(dV)+abs(x)**3+N@abs(x))))
    J = np.block([[-np.diag(c),np.eye(len(c))],
                  [N-np.diag(3*x*x+k),-2*np.diag(c)]])
    euclid = float(np.max(abs(np.linalg.eigvalsh((J+J.T)/2))))
    old,_ = metric(x,V,dx,dV,J)
    new,derivative = metric(x,y,dx,dy,J)
    # Compare the two expanded identities (2307) to the direct chain rule.
    D = (1+x*x)**2+2*y*y
    dD = 4*((1+x*x)*x*dx+y*dy)
    nsite = len(c)
    rows = []
    for a,beta,A,B,C in [
        (x**3+x,y,-4*c*(x**3+x)+(1-k)*y+2*c*x+(3*x*x+1)*b,
         -4*c*y+F+x,y),
        (2*y,-x,-6*c*y+x**3+2*F+k*x,3*c*x+y-b,-x)]:
        da = np.diag(A)+C[:,None]*N
        db = np.diag(B)
        rows.append((np.hstack((da,db))-
                    (dD/(2*D))[:,None]*np.hstack((np.diag(a),np.diag(beta))))
                    /np.sqrt(D)[:,None])
    ref = np.vstack(rows)
    frame_error = float(np.max(abs(derivative[:2*nsite]-ref)/(1+abs(ref))))
    assert max(inverse_error,drift_error,frame_error) < 2.e-9
    return dict(n=n,M=m,amplitude=amp,seed=seed,
                force=float(max(abs(small))),euclidean=euclid,
                unshifted=old,adapted=new,noise=float(max(abs(Y))),
                inverse_error=inverse_error,drift_error=drift_error,frame_error=frame_error)


if __name__ == '__main__':
    rows = [run(3,3,a,None) for a in (2,16,128,1024,8192)]
    rows += [run(4,4,a,9137) for a in (5,64,512,4096)]
    print(json.dumps(rows,indent=2))
