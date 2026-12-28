#!/usr/bin/env python3
"""Exact finite checks for Section 3 of "How many perfect matchings?". Standard library only: python3 -I -B dense.py

1. Lemma 3.1: solve the linear equations for u_i exactly on small product spaces with unequal
   factors. Check the marginals, the bound on g and the bound on the second moment.
2. Section 3.4: on twelve vertices, with all triples except those inside a fixed six-set, start from
   the soft coupling, delete the illegal tuples and restore the exact vertex marginals.
Both illustrate the proof. Neither replaces it.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate, combinations, permutations, product
from math import comb, prod
import random


def solve(A, b):
    """Gauss-Jordan elimination over the rationals"""
    n = len(A); M = [list(map(F, r)) + [F(x)] for r, x in zip(A, b)]
    for c in range(n):
        p = next(i for i in range(c, n) if M[i][c]); M[c], M[p] = M[p], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for i in range(n):
            if i != c and M[i][c]: M[i] = [x - M[i][c] * y for x, y in zip(M[i], M[c])]
    return [r[-1] for r in M]


def couple(shape, W):
    """the density f = (1-W) g of Lemma 3.1 for a function W on a product of uniform spaces"""
    r, N = len(shape), prod(shape); pts = list(product(*map(range, shape)))
    var = [(i, a) for i in range(r) for a in range(shape[i])]; at = {v: j for j, v in enumerate(var)}
    A = [[F(int(x == y)) for y in range(len(var))] for x in range(len(var))]; b = [F(0)] * len(var)
    for x in pts:
        w = W.get(x, F(0))
        for i in range(r):
            m = w * shape[i] / N; row = at[i, x[i]]; b[row] += m
            for j in range(r): A[row][at[j, x[j]]] -= m
    u = solve(A, b)
    load = max(sum(W.get(x, F(0)) for x in pts if x[i] == a) * F(shape[i], N) for i, a in var)
    e = F(sum(W.values()), N); U = sum(u[at[0, a]] for a in range(shape[0])) / shape[0]
    M = 1 + (r - 1) * U; g = {x: (1 + sum(u[at[i, x[i]]] for i in range(r))) / M for x in pts}
    f = {x: (1 - W.get(x, F(0))) * g[x] for x in pts}
    assert load < F(1, r) and min(u) >= 0
    for i, a in var: assert sum(f[x] for x in pts if x[i] == a) * F(shape[i], N) == 1
    P = (1 - r * load + (r - 1) * e) / (1 - r * load + r * e)
    assert P == 1 - load + (1 - r * load) * (load - e) / (1 - r * load + r * e)
    assert max(g.values()) <= r / (1 - load) and sum(v * v for v in f.values()) / N <= 1 / P
    return {x: v / N for x, v in f.items()}


def lemma():
    rng = random.Random(1); done = 0
    while done < 60:
        shape = rng.choice([(3, 4, 5), (4, 4, 3), (5, 6), (3, 3, 4, 4)]); r = len(shape); N = prod(shape)
        W = {x: F(rng.randint(1, 4), 4) for x in product(*map(range, shape)) if rng.random() < .15}
        load = max(sum(w for x, w in W.items() if x[i] == a) * F(shape[i], N) for i in range(r) for a in range(shape[i]))
        if W and load < F(1, r): couple(shape, W); done += 1
    print('Lemma 3.1 holds exactly in', done, 'random cases with unequal factors')


def repair():
    V = range(12); edges = [x for x in combinations(V, 3) if max(x) >= 6]
    assert 3 * min(sum(v in x for x in edges) for v in V) >= 2 * comb(11, 2)
    bad = {x for x in product(V, repeat=3) if len(set(x)) < 3 or max(x) < 6}
    f = couple((12,) * 3, {x: F(4, 5) for x in bad}); a = sum(f[x] for x in bad)
    Q = {x: sum(f[y] for y in permutations(x)) / (1 - a) for x in edges}
    inc = lambda L: [sum(w for x, w in L.items() if v in x) for v in V]
    q, s = inc(Q), F(1, 3); z = [3 * (F(1, 4) - (1 - s) * w) / s for w in q]
    assert sum(Q.values()) == 1 and sum(z) == 9 and min(z) >= 0 and max(z) <= 1
    ends = list(accumulate(z)); cuts = sorted({F(0), F(1)} | {x % 1 for x in ends}); R = Counter()
    for lo, hi in zip(cuts, cuts[1:]):
        S = {next(v for v in V if ends[v] > lo + i) for i in range(9)}; assert len(S) == 9
        top = sorted(v for v in S if v >= 6)[:3]; rest = sorted(S - set(top))
        for j in range(3): R[tuple(sorted([top[j]] + rest[2 * j:2 * j + 2]))] += (hi - lo) / 3
    assert set(R) <= set(Q) and inc({x: (1 - s) * Q[x] + s * R[x] for x in Q}) == [F(1, 4)] * 12
    print('Endpoint repair: inclusion probabilities', *sorted(set(map(str, q))), 'become 1/4')


lemma(); repair()
