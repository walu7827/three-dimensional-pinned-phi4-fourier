"""Deterministic tangent check only, not a Gibbs experiment.
Uniform Duffing orbit maintained by prescribed face drives cancelling friction.
Check the pulled-back remainder against the full adjoint, in one transverse mode.
Power series use ordinary coefficients and 55 decimal digit arithmetic.
"""
import json
import math
from decimal import Decimal as D, getcontext
getcontext().prec=55
zero=D(0)
one=D(1)


def mul(x,y,k):
    return [sum((x[j]*y[i-j] for j in range(max(0,i-len(y)+1),min(i+1,len(x)))),zero)
            for i in range(k+1)]


def shift(x,t,k):
    v=[zero]*(k+1)
    for a in reversed(x):
        v=[a+t*v[0]]+[v[j-1]+t*v[j] for j in range(1,k+1)]
    return v


def cutoff(t,k,d):
    if t<D('.25'):
        return [one]+[zero]*k
    if t>=D('.75'):
        return [zero]*(k+1)
    m=4*d+12
    norm=D(math.factorial(2*m+1))/math.factorial(m)**2
    co=[one]+[zero]*m+[-norm*((-1)**j)*math.comb(m,j)/(m+j+1) for j in range(m+1)]
    return [a*2**j for j,a in enumerate(shift(co,2*t-D('.5'),k))]


def orbit(q,p,k,eps):
    a=[q,p]
    h=[]
    for j in range(k+1):
        h.append(sum(a[i]*a[j-i] for i in range(j+1)))
        a.append((-a[j]-eps*sum(h[i]*a[j-i] for i in range(j+1)))/((j+1)*(j+2)))
    return a,[3*eps*x for x in h]


def horner(x,h):
    r=zero
    for t in reversed(x):
        r=r*h+t
    return r


def test(n,d,pin,steps,order,rounded_grid=False):
    full=d==n//2
    a=(n-1)//2 if full else d
    b=a+1 if full else n-d
    eps=one/D(n).sqrt()
    diag=[D(pin+(1 if j in (0,n) else 2)) for j in range(n+1)]
    q,p=D('.6'),D('-.3')
    # Supported on the two faces, both position and momentum directions.
    v=[one]+[zero]*(n-1)+[D('-.4')]
    w=[D('.5')]+[zero]*(n-1)+[D('.25')]
    _,pot=orbit(q,p,2*d+3,eps)
    adj=lambda j: [i for i in (j-1,j+1) if 0<=i<=n]
    y=[[v[j],w[j]] for j in range(n+1)]
    for k in range(2*d):
        for j in range(n+1):
            if not full and a<j<b:
                y[j].append(zero)
                continue
            force=sum(y[i][k] for i in adj(j))-diag[j]*y[j][k]
            force-=sum(pot[i]*y[j][k-i] for i in range(k+1))
            if j in (0,n):
                force-=(k+1)*y[j][k+1]
            y[j].append(force/((k+1)*(k+2)))
    init={a:y[a][:2*a+2],b:y[b][:2*(n-b)+2]}
    # A row of J^{-1} chosen to see the central leakage.
    P=[D(j+1)/(n+1) for j in range(n+1)]
    Q=[(-1)**j*D(j+1)/(n+2) for j in range(n+1)]
    lhs=sum(P[j]*v[j]+Q[j]*w[j] for j in range(n+1))
    leak=zero
    h=one/steps
    k=order
    l=k+2*d+2
    for it in range(steps):
        # Divide the integer index directly so quarter points are exact.
        t=h*it if rounded_grid else D(it)/steps
        orb,V=orbit(q,p,l,eps)
        q=horner(orb,h)
        p=horner([j*orb[j] for j in range(1,len(orb))],h)
        # Row evolves by -row times the unmodified tangent generator.
        xx=[[x] for x in P]
        yy=[[x] for x in Q]
        for i in range(k):
            for j in range(n+1):
                r=diag[j]*yy[j][i]-sum(yy[z][i] for z in adj(j))
                r+=sum(V[z]*yy[j][i-z] for z in range(i+1))
                xx[j].append(r/(i+1))
                yy[j].append((-xx[j][i]+(yy[j][i] if j in (0,n) else zero))/(i+1))
        P=[horner(x,h) for x in xx]
        Q=[horner(x,h) for x in yy]
        chi=cutoff(t,l,d)
        target={j:mul(shift(init[j],t,l),chi,l) for j in (a,b)}
        def integ(x,y):
            prod=mul(x,y,k)
            return h*horner([z/(j+1) for j,z in enumerate(prod)],h)
        for j,direction in ((a,-1),(b,1)):
            cur=target[j]
            prev=target[j-direction] if full else [zero]*(l+1)
            if not full:
                leak+=integ(yy[j-direction],cur)
            while True:
                r=len(cur)-3
                nonlin=mul(V,cur,r)
                out=[(i+2)*(i+1)*cur[i+2]+diag[j]*cur[i]+nonlin[i]-prev[i] for i in range(r+1)]
                if j in (0,n):
                    face=[x+(i+1)*cur[i+1] for i,x in enumerate(out)]
                    lhs+=integ(yy[j],face)
                    break
                prev,cur=cur,out
                j+=direction
    return dict(n=n,d=d,pin=pin,steps=steps,order=order,full=full,
                rounded_grid=rounded_grid,
                propagated=float(lhs),leak=float(leak),error=float(abs(lhs-leak)))


if __name__=='__main__':
    data=[test(n,d,pin,N,k) for n,d,pin in ((4,1,1),(4,2,1),(6,2,7),(7,3,7))
          for N,k in ((16,28),(32,38),(48,44))]
    # Preserve the failed non-dyadic grid experiment for comparison.
    data.extend(test(n,d,pin,48,44,True) for n,d,pin in ((4,1,1),(4,2,1),(6,2,7),(7,3,7)))
    print(json.dumps(data,indent=2))
