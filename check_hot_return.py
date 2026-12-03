"""Independent oscillator quadrature and interval summaries for hot_return.cpp."""
import csv
import math
import statistics as st
import sys


def rate(n):
    # E=1, Q(0)=sqrt(2), speed=0. Quarter period parameter Q=sqrt(2)cos(u).
    # dt=du/sqrt(1+cos(u)^2), primitive of Q is asin(sin(u)/sqrt(2))*sqrt(2).
    u = [(k+.5)*math.pi/(2*n) for k in range(n)]
    w = [1/math.sqrt(1+math.cos(x)**2) for x in u]
    v = [math.sqrt(2)*math.asin(math.sin(x)/math.sqrt(2)) for x in u]
    return 2*sum(t*x*x for t,x in zip(w,v))/sum(w)


if __name__ == '__main__':
    c = rate(8192)
    assert abs(c-rate(4096)) < 1.e-12
    if '--rate' in sys.argv:
        print(c)
        sys.exit()
    print('two-face coefficient',c)
    with open('round49_hot_return.csv') as f:
        rows = list(csv.DictReader(f))
    assert len(rows)==len({r['seed'] for r in rows})==96
    for d,B in [(d,B) for d in (0.4,None) for B in (256,1024,4096,16384)]:
        d = d or 1/math.sqrt(B)
        sample = [r for r in rows if int(r['energy'])==B and float(r['d'])==d]
        assert len(sample)==12
        assert all(0<float(r[k])<=float(r['horizon']) for r in sample
                   for k in ('fine_hit','coarse_hit')), 'censoring requires separate reporting'
        x = [float(r['fine_hit'])*2*c/B for r in sample]
        y = [float(r['coarse_hit'])*2*c/B for r in sample]
        print(d,B,'fine, SE, coarse, mean absolute paired difference, max sampled cold fraction')
        print(st.mean(x),st.stdev(x)/math.sqrt(len(x)),st.mean(y),
              st.mean(abs(a-b) for a,b in zip(x,y)),
              max(float(r['fine_max_cold_fraction']) for r in sample))
