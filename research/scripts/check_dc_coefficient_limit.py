"""Recompute separately the physical Gibbs matrix and true quadratic
compression at each h, solving at zero width before differencing."""
import json
import numpy as np
from check_layer_momentum_return import model
from check_dc_heat_coefficient import calc
from check_section_response import layer
def run(n,degree,nodes):
    K,e,c,H=layer(n,1);target=calc(n,1,ages=(.75,))
    def obs(h):
        T,p,j,b=model(n+1,h,nodes,degree,added_pin=3*(e-h)*c);sel=j==2
        return np.array([.5-b@np.linalg.solve(T,b),.5-b[sel]@np.linalg.solve(T[np.ix_(sel,sel)],b[sel])])
    g=obs(0);assert max(abs(g-target['G_harmonic']))<1e-10
    rows=[]
    for h in [.02,.005,.00125,.0003125]:
        inc=(obs(h)-g)/h**2
        rows.append(dict(h=h,total=float(inc[0]),static=float(inc[1]),quartic=float(inc[0]-inc[1])))
    for key,ref in [('total','total_per_h2'),('static','static'),('quartic','quartic')]:
        assert abs(rows[-1][key]-target[ref])<.012*max(.001,abs(target[ref])),(key,rows[-1],target)
    return dict(n=n,M=1,degree=degree,nodes=nodes,Taylor=target,rows=rows)
if __name__=='__main__':print(json.dumps([run(2,4,100),run(2,6,110),run(3,4,102)],indent=2))
