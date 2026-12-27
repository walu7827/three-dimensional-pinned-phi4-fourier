"""Enumerate the labelled cumulant partitions used in ROUND11_TWO_TIMES.

The finite check covers combinatorics and available matrix bounds only.
No sampling or large-volume dynamics is used.
"""
from collections import Counter
from itertools import combinations, product
import json


def partitions(xs):
    if not xs:
        yield ()
        return
    # Connected cumulants have even size by simultaneous sign reversal.
    for size in range(2, len(xs)+1, 2):
        for other in combinations(xs[1:], size-1):
            block = (xs[0],) + other
            for rest in partitions(tuple(i for i in xs if i not in block)):
                yield (block,) + rest


def span(edges, vertices):
    seen = {next(iter(vertices))}
    for _ in vertices:
        for a, b, _ in edges:
            if a in seen or b in seen:
                seen.update((a,b))
    return seen == vertices


def two_trees(edges, vertices):
    # Sum squares down each tree. Other edges need only bounded entries.
    for ii in combinations(range(len(edges)), len(vertices)-1):
        if (span([edges[i] for i in ii], vertices)
                and span([e for i,e in enumerate(edges) if i not in ii], vertices)):
            return True
    return False


def simplify(edges):
    # Remove loops into vertex weights. Contract a degree-two vertex
    # by matrix multiplication, losing any entrywise gain on its legs.
    edges = [e for e in edges if e[0] != e[1]]
    vertices = set(a for e in edges for a in e[:2])
    for x in sorted(vertices):
        hits = [e for e in edges if x in e[:2]]
        if len(hits) == 2 and len(vertices) > 2:
            a,b = [v if u == x else u for u,v,g in hits]
            return simplify([e for e in edges if x not in e[:2]]+[(a,b,'')])
    return edges, vertices


def gain(edges, d):
    e, vertices = simplify(edges)
    for i,j in combinations(range(len(e)),2):
        if {e[i][2],e[j][2]} == {'s','r'}:
            if two_trees([x for k,x in enumerate(e) if k not in (i,j)], vertices):
                return 'both'
    if d >= 1:
        for i,(_,_,g) in enumerate(e):
            if not g or not two_trees(e[:i]+e[i+1:], vertices):
                continue
            if g == 'sum':
                return 'sum'
            if d >= 2:
                return 'one'
    return None


def run():
    result, discarded, total = Counter(), Counter(), 0
    critical_swaps = set()
    for p,q in product((4,2), repeat=2):
        # S has one chosen p derivative. X represents chi, block zero.
        S,R = tuple(range(p)),tuple(range(p,p+q))
        site = lambda i: 'S' if i in S else 'R'
        good = lambda i: i != (p-1 if i in S and p==4 else
                               p+q-1 if i in R and q==4 else -2)
        code = lambda block: str(sum(i in S for i in block))+str(sum(i in R for i in block))
        for deriv in S:
            for part in partitions((-1,)+tuple(i for i in S+R if i!=deriv)):
                c = (deriv,)+part[0][1:]
                if not any(i in R for i in c) and not any(
                        len(set(map(site,blk)))>1 for blk in part[1:]):
                    discarded['disconnected'] += 1
                    continue
                edges = [('C',site(i),site(i).lower() if good(i) else '') for i in c]
                base = 8-p-q+abs(4-len(c))//2
                choices = []
                for j,blk in enumerate(part[1:]):
                    if len(blk)==2:
                        a,b = map(site,blk)
                        opts = [(2,[(a,b,'')],code(blk)+'D')]
                        if a != b:
                            opts.append((0,[(a,b,'sum' if all(map(good,blk)) else '')],'11H'))
                        choices.append(opts)
                    else:
                        es = [('K'+str(j),site(i),site(i).lower() if good(i) else '')
                              for i in blk]
                        choices.append([(len(blk)//2-1,es,code(blk))])
                for select in product(*choices):
                    total += 1
                    d = base+sum(cost for cost,_,_ in select)
                    graph = edges+sum((es for _,es,_ in select),[])
                    assert all(sum((v==a)+(v==b) for a,b,_ in graph)%2==0
                               for v in {z for e in graph for z in e[:2]})
                    if d>=4:
                        discarded['order_at_least_four'] += 1
                        continue
                    rest = ','.join(sorted(k for _,_,k in select))
                    shape = f'{p}{q} C{code(c)} {rest}'.strip()
                    g = gain(graph,d)
                    if g is None:
                        assert d==3, (shape,graph)
                        if shape=='44 C11 11D,11H,11H':
                            g='four_parallel'
                        else:
                            assert shape in ('44 C20 02D,11H,11H','42 C20 11H,11H'),shape
                            g='opposite_packets'
                            key = (p,q,tuple(sorted(c)),part[1:],deriv)
                            critical_swaps.add(key)
                    result[f'{d} {shape} {g}'] += 1
    for p,q,c,rest,deriv in critical_swaps:
        assert (p,q,c,rest,next(i for i in c if i!=deriv)) in critical_swaps
    assert sum(result.values())+discarded['order_at_least_four']==total
    return dict(connected_labelled=total,counts=dict(discarded),
                before_split_unit='disconnected counts are before expanding cross covariances',
                low_order=dict(sorted(result.items())))


if __name__ == '__main__':
    print(json.dumps(run(),indent=2))
