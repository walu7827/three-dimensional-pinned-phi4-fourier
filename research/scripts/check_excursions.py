"""Exact finite-state checks of the probability identities in Round 48.

States 0,1 are inside, 2 is intermediate and 3 is remote. All rational
transition probabilities are illustrative. No microscopic limit is tested.
"""
from fractions import Fraction as F
import json


def mul(x, matrix):
    return [sum(a*b for a, b in zip(x, col)) for col in zip(*matrix)]


def solve(rows, rhs):
    a = [[F(x) for x in row] + [F(y)] for row, y in zip(rows, rhs)]
    for i in range(len(a)):
        k = next(k for k in range(i, len(a)) if a[k][i])
        a[i], a[k] = a[k], a[i]
        a[i] = [z/a[i][i] for z in a[i]]
        for k in range(len(a)):
            if k != i:
                a[k] = [v-a[k][i]*w for v, w in zip(a[k], a[i])]
    return [row[-1] for row in a]


def balance(kernel):
    return [[int(i == j)-kernel[j][i] for j in range(len(kernel))]
            for i in range(len(kernel))]


def potential(start, kernel):
    return solve(balance(kernel), start)


def hit(start, kernel, cut):
    # First entry measure (no subsequent visits).
    visits = potential(start[:cut], [row[:cut] for row in kernel[:cut]])
    return [F(0)]*cut + mul(visits, [row[cut:] for row in kernel[:cut]])


def one(e, slow, alpha):
    initial = [F(2, 5), F(3, 5), F(0), F(0)]
    p = [[F(1, 2)-e, F(1, 2), e, 0],
         [F(1, 3), F(2, 3)-2*e, 2*e-e*e, e*e],
         [F(1, 4), F(1, 4), F(1, 2)-e, e],
         [0, 0, slow, 1-slow]]
    assert all(sum(row) == 1 and min(row) >= 0 for row in p)
    pi = solve(balance(p)[:3]+[[1]*4], [0, 0, 0, 1])
    assert mul(pi, p) == pi
    core = sum(pi[:2])
    cond = [pi[0]/core, pi[1]/core, 0, 0]
    step = mul(cond, p)
    assert sum(abs(a-b) for a, b in zip(step, cond)) == 2*sum(step[2:])
    s = [[a-alpha*w*int(i < 2) for a, w in zip(row, initial)]
         for i, row in enumerate(p)]
    assert min(map(min, s)) >= 0
    u = potential(initial, s)
    assert alpha*sum(u[:2]) == 1 and [x/sum(u) for x in u] == pi
    near = hit(initial, s, 2)
    far = hit(initial, s, 3)
    first = potential(near, s)
    assert first[2:] == u[2:]
    assert core == 1/(1+alpha*sum(first[2:]))
    assert 0 < sum(far) < sum(near) and u[3] > sum(far)/slow
    for horizon in [0, 1, 4, 17]:
        state, early = far, F(0)
        for _ in range(horizon):
            early += state[3]
            state = mul(state, s)
        late = potential(state, s)[3]
        for w2, w3 in [(1, 1), (3, 11)]:
            assert w2*first[2]+w3*first[3] == w2*u[2]+w3*(early+late)
    return dict(exit=str(e), return_rate=str(slow), alpha=str(alpha),
                inside_mass=str(core), first_exit=str(sum(near)),
                first_remote=str(sum(far)), expected_remote_visits=str(u[3]))


if __name__ == '__main__':
    cases = [one(e, slow, alpha)
             for e in (F(1, 40), F(1, 10000))
             for slow in (F(1, 2), e**2, e**5)
             for alpha in (F(1, 8), F(1, 3))]
    print(json.dumps(dict(model="finite rational identity check", cases=cases),
                     indent=2))
