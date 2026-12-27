"""R118. One-column fixed board, exact finite 2/4/6 alternating model.
A pair of symmetric triples realizes the removed six-line permutations as
a second time-domain system, checked against complex Schur elimination."""
import json,itertools,math
import numpy as np
from check_section_response import layer
from check_first_covariance import expm
def run():
    n=m=1;_,eps,_,H=layer(n,m);V=len(H);I=np.eye(V);z=0*I
    e,Q=np.linalg.eigh(H);S=np.block([[(Q*e**-.5)@Q.T,z],[z,I]])
    A=np.linalg.solve(S,np.block([[z,I],[-H,-I]])@S);q,p=S[:,:V],S[:,V:]
    N=2*V;idx={j:list(itertools.combinations_with_replacement(range(N),j)) for j in (2,3,4,6)}
    def rep(j):
        a=np.zeros((N**j,len(idx[j])))
        for k,item in enumerate(idx[j]):
            t=sorted(set(itertools.permutations(item)));a[np.ravel_multi_index(np.array(t).T,(N,)*j),k]=len(t)**-.5
        return a
    U={j:rep(j) for j in idx}
    def lift(y,ax=0):return np.moveaxis(np.tensordot(A.T,y,axes=(1,ax)),0,ax)
    def gen(j):
        y=U[j].reshape((N,)*j+(-1,));return U[j].T@sum(lift(y,i) for i in range(j)).reshape(N**j,-1)
    L={j:gen(j) for j in idx};u3=U[3];d3=u3.shape[1]
    emb=np.kron(u3,u3).T@U[6]
    swap=np.eye(d3*d3).reshape(d3,d3,-1).transpose(1,0,2).reshape(d3*d3,-1)
    def coarse(j,rev):
        y=U[j].reshape((N,)*j+(-1,));pref=-eps*j*(3 if rev else 1)*math.sqrt((j+1)*(j+2))
        der=q if rev else p;third=p if rev else q
        x=np.tensordot(der.T,y,axes=(1,0)).reshape(V,N**(j-1),-1)
        loc=np.einsum('ia,ja,ka->ijka',q,q,third).reshape(N**3,V)
        raw=np.einsum('al,lbj->abj',loc,x).reshape(N**(j+2),-1)*pref
        return (U[4].T@raw if j==2 else np.kron(u3,u3).T@raw)
    a,b=coarse(2,False),coarse(2,True);u,v=coarse(4,False),coarse(4,True)
    trip=np.kron(L[3],np.eye(d3))+np.kron(np.eye(d3),L[3]);dc=len(a.T);dq=len(a)
    ch=U[2].T@(np.diag([0.,0.,.5,-.5]).ravel()*2**.5)
    def make(coupling,removed):
        l6=trip if removed else L[6];up=u if removed else emb.T@u
        dn=v.T@(emb@emb.T-swap/20) if removed else v.T@emb
        d=len(l6);g=np.zeros((dc+dq+d,)*2);g[:dc,:dc]=L[2];g[dc:dc+dq,dc:dc+dq]=L[4];g[-d:,-d:]=l6
        g[:dc,dc:dc+dq]=coupling*b.T;g[dc:dc+dq,:dc]=coupling*a
        g[dc:dc+dq,-d:]=coupling*dn;g[-d:,dc:dc+dq]=coupling*up
        src=np.r_[ch,np.zeros(dq+d)]
        return g,src
    err=0.;rows=[]
    for zz in (1.5+.3j,2.+1.4j):
        inv=lambda mat:np.linalg.solve(zz*np.eye(len(mat))-mat,np.eye(len(mat)))
        total=(v.T@emb)@inv(L[6])@(emb.T@u);exc=v.T@swap@inv(trip)@u/20
        for removed in (False,True):
            g,s=make(1.,removed)
            sig=b.T@inv(L[4]+total-(exc if removed else 0))@a
            val=ch@inv(L[2]+sig)@ch
            err=max(err,abs(val-s@np.linalg.solve(zz*np.eye(len(g))-g,s)))
    rows=[]
    for strength in (.125,.5,1.):
        vals=[]
        for removed in (False,True):
            G,s=make(strength,removed);d=len(G);aug=np.zeros((d+2,d+2));aug[:d,:d]=G
            aug[:d,d]=s;aug[d,d+1]=1;T=1.9
            vals.append(float(s@expm(T*aug)[:d,-1]/T))
        rows.append(dict(strength=strength,time=T,full=vals[0],without_mark=vals[1],
                         signed_difference=vals[0]-vals[1]))
    assert err<1e-11
    return dict(n=1,M=1,note='all spectator triples overlap on this board; correlation before heat loss sign',
                schur_max_error=float(err),rows=rows)
if __name__=='__main__':print(json.dumps(run(),indent=2))
