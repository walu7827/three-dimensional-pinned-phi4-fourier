"""Full weighted descent, including lower terms. Integer Gibbs divergence algebra."""
from collections import defaultdict
import json
from check_through_current import add, scale, mul, diff


def run(n, M, extra, marked):
    D = M*M
    N = (n+1)*D
    a = (n-1)//2
    b = a+1
    W = 5+2*a+extra
    assert a >= 1 and extra in (2,4,6)

    def depth(i):
        r = (i % N)//D
        return min(r,n-r)

    def neighbors(i):
        r,x=divmod(i,D)
        j,k=divmod(x,M)
        return [r*D+M*((j+u)%M)+(k+v)%M for u,v in
                [(1,0),(-1,0),(0,1),(0,-1)]]+[s for s in (i-D,i+D) if 0<=s<N]

    def wt(t):
        return len(t)+sum(i>=N for i in t)

    def weight(p):
        return max(map(wt,p),default=-100)

    def keep(p,S):
        return {t:c for t,c in p.items() if all(i%N in S for i in t)}

    def active(r):
        return [i for i in range(N) if depth(i)>=r]

    # All three physical coefficients and the units Q,P,omega are one.
    x=[{(i,):1} for i in range(N)]
    y=[{(i+N,):1} for i in range(N)]
    L=[add(scale(1+len(neighbors(i)),x[i]),
           *(scale(-1,x[j]) for j in neighbors(i))) for i in range(N)]
    U=[add(L[i],{(i,i,i):1}) for i in range(N)]
    drift=y+[scale(-1,p) for p in U]
    single=y+[{(i,i,i):-1} for i in range(N)]

    def act(p,field=drift,sites=None):
        out=defaultdict(int)
        for t,c in p.items():
            for j,i in enumerate(t):
                if sites is None or i%N in sites:
                    for z,d in field[i].items():
                        out[tuple(sorted(t[:j]+t[j+1:]+z))]+=c*d
        return {t:c for t,c in out.items() if c}

    def T(p,r):
        return act(p,single,set(active(r)))

    def star(i,p):
        return add(mul((U+y)[i],p),scale(-1,diff(p,i)))

    def divmod_outer(p,r):
        # Return canonical remainder and coefficients of outer position divergences.
        todo=p.copy()
        rest={}
        G=defaultdict(lambda:defaultdict(int))
        while todo:
            t,c=todo.popitem()
            if not c:
                continue
            for i in t:
                k=1 if i>=N else 3
                if depth(i)<r and t.count(i)>=k:
                    s=list(t)
                    for _ in range(k):
                        s.remove(i)
                    s=tuple(s)
                    if i<N:
                        G[i][s]+=c
                    change=add({t:c},scale(-1,star(i,{s:c})))
                    for m,v in change.items():
                        todo[m]=todo.get(m,0)+v
                    break
            else:
                rest[t]=rest.get(t,0)+c
        return {t:c for t,c in rest.items() if c},G

    def R(p,r):
        return divmod_outer(p,r)[0]

    def coef(f,r,i,kind):
        # Retain all older exponents, set the other variables in this shell to zero.
        pattern={'p':(N+i,), 'q':(i,), 'cube':(i,i,i)}[kind]
        return {tuple(j for j in t if depth(j)!=r):c for t,c in f.items()
                if tuple(j for j in t if depth(j)==r)==pattern}

    def outside_removed(p,r):
        return keep(p,set(active(r)))

    z=[{} for _ in range(N)]
    I,J=a*D,b*D
    off=0 if marked else J
    z[I]=mul(y[J],add({(off,)*extra:-1},{():-1}))
    if n%2:
        z[J]=mul(y[I],{(I,)*extra:1})

    def defect(i):
        return add(act(act(z[i])),mul({(i,i):3},z[i]),
                   scale(1+len(neighbors(i)),z[i]),
                   *(scale(-1,z[j]) for j in neighbors(i)))

    for r0,end,step in [(a,0,-1),(b,n,1)]:
        for r in range(r0,end,step):
            for i in range(r*D,(r+1)*D):
                z[i+step*D]=defect(i)
    g=[defect(i) for i in range(N)]
    assert not any(g[D:n*D])
    f=add(*(star(i,z[i]) for i in range(N)),
          *(star(N+i,act(z[i])) for i in range(N)))
    assert act(f)==add(*(star(N+i,g[i]) for i in range(N)))
    assert weight(f)<=W
    fr=f
    prev_sources={}
    lower_counts=[0,0,0]
    chains=[{},{}]
    corrections=[{},{}]
    for r in range(a+1):
        w=W-2*r
        assert weight(fr)<=w
        h=R(act(fr),r)
        Lf=add(h,scale(-1,T(fr,r)))
        assert weight(Lf)<=w-1
        lower_counts[0]+=len(Lf)
        if r:
            assert h==add(*(star(N+i,v) for i,v in prev_sources.items()))
            dy=add(*(diff(v,N+i) for i,v in prev_sources.items()))
            assert weight(dy)<=w-3
            lower_counts[1]+=len(dy)
        if r==a:
            break
        nxt,G=divmod_outer(fr,r+1)
        sources={}
        for i in active(r):
            if depth(i)!=r:
                continue
            nxt_i=i+D if i//D==r else i-D
            v=R(G[i],r+1)
            sources[nxt_i]=v
            # Full principal part, including marked older variables.
            lead={}
            for t,c in fr.items():
                if t.count(i)<3:
                    continue
                q=list(t)
                for _ in range(3):
                    q.remove(i)
                if all(j<N and q.count(j)<=2 for j in q if depth(j)<=r):
                    lead[tuple(q)]=c
            rem=add(v,scale(-1,lead))
            assert weight(rem)<=w-5
            lower_counts[2]+=len(rem)
            S=coef(fr,r,i,'cube')
            Z=add(h,scale(-1,Lf))
            fq=coef(fr,r,i,'q')
            assert T(fq,r+1)==coef(Z,r,i,'q')
            left=T(T(S,r+1),r+1)
            right=add(coef(Z,r,i,'p'),scale(-1,fq),T(coef(Z,r,i,'cube'),r+1))
            assert left==right
            if i%D==0:
                side=int(i//D!=r)
                B=outside_removed(S,a)
                prev=chains[side].get(r-1,{})
                err=add(T(T(B,a),a),scale(-1,prev))
                if r:
                    assert weight(err)<=w-3
                chains[side][r]=B
                corrections[side][r]=err
        prev_sources=sources
        fr=nxt
    sizes=[]
    for side in range(2):
        l=chains[side][a-1]
        for _ in range(2*a):
            l=T(l,a)
        # T^(2a) B_last = E_0 + T^2 E_1 + ... + T^(2a-2) E_last.
        total={}
        for r in reversed(range(a)):
            total=add(T(T(total,a),a),corrections[side][r])
        assert l==total
        sizes.append([len(corrections[side][r]) for r in range(a)])
    return dict(n=n,M=M,extra=extra,marked=marked,weight=W,terms=len(f),
                central_terms=len(fr),lower_counts=lower_counts,errors_by_column=sizes)


if __name__=='__main__':
    rows=[run(n,M,d,t) for n,M,d in [(3,1,4),(4,1,2),(5,1,4),(7,1,6),(3,3,2),(5,3,2)]
          for t in (False,True)]
    assert all(sum(row['lower_counts'][i] for row in rows)>0 for i in range(3))
    print(json.dumps(rows,indent=2))
