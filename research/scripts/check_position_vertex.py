"""Periodic bulk quartic vertex. Normalized Fourier sums for two small, returning
momentum transfers. The k average is exact on eight points per direction."""
import numpy as np,json
from itertools import product

def grid(n):return 2*np.pi*np.array(list(product(range(n),repeat=3)))/n
def symbol(k,mass):return 2*np.sin(k[...,0])*(7-2*np.cos(k).sum(-1)+mass)
def run(n,mass,direct=False):
    k=grid(n if direct else 8)
    d=2*np.pi/n*np.vstack([np.eye(3),-np.eye(3)])
    square=0.;err=0.;null=0.
    for u,v in product(d,repeat=2):
        h=k+v
        vertex=(symbol(k,mass)+symbol(u-k,mass)+symbol(-h,mass)+symbol(h-u,mass))/4
        diff=(symbol(k,mass)-symbol(k-u,mass)-symbol(h,mass)+symbol(h-u,mass))/4
        err=max(err,np.max(abs(vertex-diff)))
        null=max(null,np.max(abs(symbol(k,mass)+symbol(u-k,mass)+symbol(-k,mass)+symbol(k-u,mass))))
        square+=np.mean(vertex**2)/n**6
    return dict(n=n,hartree_mass_shift=mass,unweighted=36/n**6,squared_vertex=square,
        scaled_weight=n**10*square,max_identity_error=err,exact_return_max=null)
if __name__=='__main__':
    rows=[run(n,.16) for n in [8,12,16,24,32,64,128]]+[run(24,.31)]
    assert abs(run(12,.16,True)['scaled_weight']-rows[1]['scaled_weight'])<1e-10
    assert max(r['max_identity_error']+r['exact_return_max'] for r in rows)<1e-12
    assert abs(rows[6]['scaled_weight']/rows[5]['scaled_weight']-1)<.02
    print(json.dumps(rows,indent=2))
