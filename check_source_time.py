"""Finite independent graph check for (141), with unlabelled parallel legs.

All possible multiplicities of old legs consumed at each vertex are used.
The derivative is one of those old legs. We check every internal edge for
removability, so neither its identity nor the special Y label is needed.
"""
from collections import Counter
from itertools import combinations, product
import json


def histories(k, free=(3,3), edges=((0,1),)):
    new=len(free)
    if not k:
        if sum(free)==2:
            yield edges+tuple((i,new) for i,n in enumerate(free) for _ in range(n))
        return
    if sum(free)==0 or sum(free)>2+4*k:
        return
    for used in product(*(range(min(n,4)+1) for n in free)):
        r=sum(used)
        if not 1<=r<=4:
            continue
        added=tuple((i,new) for i,n in enumerate(used) for _ in range(n))
        yield from histories(k-1,tuple(a-b for a,b in zip(free,used))+(4-r,),edges+added)


def tree(vertices, edges):
    seen={min(vertices)}
    for _ in range(len(vertices)):
        for x,y in edges:
            if x in seen or y in seen:
                seen.update((x,y))
    return seen==vertices


def split(vertices, edges):
    n=len(vertices)-1
    assert len(edges)==2*n
    for rest in combinations(range(1,len(edges)),n-1):
        left={0,*rest}
        if tree(vertices,[edges[i] for i in left]) and tree(
                vertices,[e for i,e in enumerate(edges) if i not in left]):
            return True
    return False


def check(k):
    sizes=Counter()
    example=None
    for edges in histories(k):
        root=k+2
        degrees=Counter(v for e in edges for v in e)
        assert degrees[root]==2 and all(degrees[v]==4 for v in range(root))
        found=False
        for size in range(2,root+1):
            for sub in combinations(range(root),size):
                A=set(sub)
                if sum((x in A) != (y in A) for x,y in edges)!=2:
                    continue
                internal=[e for e in edges if set(e)<=A]
                assert len(internal)>=3
                for edge in set(internal):
                    rest=internal.copy()
                    rest.remove(edge)
                    assert split(A,rest)
                found=True
                sizes[size]+=1
                if size==root and example is None:
                    example=edges
                break
            if found:
                break
        assert found
    return dict(new_force_count=k,patterns=sum(sizes.values()),
                smallest_two_edge_boundary_size=dict(sorted(sizes.items())),
                first_example_with_no_proper_two_edge_boundary=example)


if __name__=='__main__':
    print(json.dumps([check(k) for k in range(1,5)],indent=2))
