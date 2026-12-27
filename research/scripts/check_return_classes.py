"""Exact finite coloring and path-count check. Signed products, no sampling
of the microscopic dynamics and no substitute for the time-decay proof."""
import itertools,json
from fractions import Fraction
from collections import defaultdict
from math import factorial
def test(classes,steps,h):
    n=len(classes);m=len(steps);base=list(range(n));c=len(set(classes))
    # Compress staying edges; switching edges always change the micro-label.
    idx=[0]+[i+1 for i,x in enumerate(steps) if x=='c']
    e=len(idx)-1;rmax=max(classes.count(x) for x in set(classes))
    direct=defaultdict(int);byfirst=defaultdict(int);counts=defaultdict(int);seen_mask={}
    for seq in itertools.product(base,repeat=e+1):
        if any(a==b for a,b in zip(seq,seq[1:])):continue
        labels=[classes[x] for x in seq];distinct={};rep=[];distinct_pos=[]
        for j,x in enumerate(labels):
            if x in distinct:rep.append((j,distinct[x]))
            else:distinct[x]=j;distinct_pos.append(j)
        # Compute product using all micro-labels, including the staying slots.
        slots=[seq[0]];j=0
        for x in steps:
            if x=='c':j+=1
            slots.append(seq[j])
        val=1
        for t,(x,y) in enumerate(zip(slots,slots[1:])):val*=((3+x*5+y*7+t*4+x*y)%9)-4
        if len(rep)>=h:
            tag=tuple(rep[:h]);direct[seq[0],seq[-1]]+=val
            counts['row',tag,seq[0]]+=1;counts['col',tag,seq[-1]]+=1
        # Alternative sum over all possible first-return patterns. Impose the
        # equalities exactly; color on the fresh slots checks mutual distinctness.
        for js in itertools.combinations(range(1,e+1),h):
            fresh=tuple(k for k in range(js[-1]+1) if k not in js)
            z=tuple(labels[k] for k in fresh);r=len(z)
            if r>c:continue
            if z not in seen_mask:
                active=tuple(sorted(set(z)));hits=0
                for color in itertools.product(range(r),repeat=len(active)):
                    lookup=dict(zip(active,color))
                    hits+=len({lookup[x] for x in z})==r
                seen_mask[z]=Fraction(hits*r**r,r**len(active)*factorial(r))
            for old in itertools.product(*[tuple(k for k in fresh if k<j) for j in js]):
                if all(labels[j]==labels[k] for j,k in zip(js,old)):
                    byfirst[seq[0],seq[-1]]+=val*seen_mask[z]
    assert all(direct[k]==byfirst[k] for k in set(direct)|set(byfirst))
    cnt=max(counts.values(),default=0); cap=rmax**h*n**(e-h)
    assert cnt<=cap and cnt>0
    return dict(labels=classes,steps=steps,returns=h,max_fixed_end_assignments=cnt,count_upper=cap,
                colors_checked=len(seen_mask),largest_signed_entry=max(map(abs,direct.values())))
if __name__=='__main__':print(json.dumps([test([0,1,2,3],'csccc',1),test([0,1,2,3],'ccscc',2),test([0,0,1,1,2],'csccc',2),test([0,0,1,1,2],'sccc',1)],indent=2))
