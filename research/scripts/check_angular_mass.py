"""Independent bare infinite-volume static check for the R102 spectral mass, ell=1."""
import json
import numpy as np
from check_angular_return import kernel


def mass(grid,layers):
    theta=2*np.pi*np.arange(grid)/grid
    a=7-2*np.cos(theta)[:,None]-2*np.cos(theta)[None,:]
    v=np.sqrt(a*a-4)
    r=2/(a+v)
    t=4/(a+2+np.sqrt((a+2)**2-16))
    c=float((1/v).mean())
    ans=0.; normal=0.; norm=0.
    for m in range(1,layers+1):
        beta=np.fft.ifft2(t**m/2).real
        C=np.fft.ifft2(r**m/v).real
        normal=max(normal,abs(beta.sum()-2.**(-m-1)))
        feature=9*beta**2*(c*c-C*C)
        norm+=float((beta**2).sum())
        ans+=float(feature.sum())
    # Analytic normal tail bound using positivity and its exact slice mass.
    bound=9*c*c/12*(.25**layers)
    # Compare low-order Neumann sums constructed directly in physical space.
    tr=kernel(8)
    direct=0.
    for (m,u,vv),w in tr.items():
        C=float(np.fft.ifft2(r**m/v).real[u%grid,vv%grid])
        direct+=9*w*w*(c*c-C*C)
    assert normal<1e-13 and direct<ans
    return dict(grid=grid,normal_layers=layers,bare_variance=c,static_mass=ans,
                squared_kernel_sum=norm,kernel8_mass=direct,normal_tail_bound=bound,
                normal_row_error=float(normal))


if __name__=='__main__':
    print(json.dumps([mass(32,12),mass(64,24),mass(96,36)],indent=2,sort_keys=True))
