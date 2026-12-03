"""Summarize first passages using whole independent paths as sampling units."""
import csv
import math
import statistics as st
from check_hot_return import rate

c = rate(8192)
assert abs(c-rate(4096)) < 1.e-12
with open('round50_resonant_pair.csv') as inp:
    rows = list(csv.DictReader(inp))
assert len(rows) == len({r['seed'] for r in rows}) == 72
print('U sign fine se coarse mean_abs_diff min_hot max_cold fine_balance coarse_balance')
for u in (2048,8192,32768):
    for sign in (1,-1):
        obs = [r for r in rows if int(r['U'])==u and int(r['sign'])==sign]
        assert len(obs)==12
        assert all(0<float(r[k])<=float(r['cap']) for r in obs for k in ('fine','coarse')), 'censored'
        x,y = [[4*c*float(r[k])/u for r in obs] for k in ('fine','coarse')]
        out = [st.mean(x),st.stdev(x)/math.sqrt(len(x)),st.mean(y),
               st.mean(abs(a-b) for a,b in zip(x,y)),
               min(float(r['min_hot']) for r in obs)]
        out += [max(float(r[k]) for r in obs) for k in ('max_cold','fine_balance','coarse_balance')]
        print(u,sign,*[format(v,'.7g') for v in out])
