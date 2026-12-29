#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Exact finite checks for Section 3 of "Domino tilings of bent strips and Latin squares with several symbols in a cell". Standard library only."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial as fac, prod
from random import Random


def regular(n, c, top):
    """All n x n matrices with entries 0..top and all line sums c, one row order each."""
    rows = [r for r in product(range(top + 1), repeat=n) if sum(r) == c]

    def go(i, left):
        if i == n - 1:
            if max(left) <= top:
                yield (tuple(left),)
            return
        for r in rows:
            rest = [x - y for x, y in zip(left, r)]
            if min(rest) >= 0:
                for m in go(i + 1, rest):
                    yield (r,) + m
    yield from go(0, [c] * n)


def support(m):
    n = len(m)
    return sum(all(m[i][p[i]] for i in range(n)) for p in permutations(range(n)))


def permanent(m):
    n = len(m)
    return sum(prod(m[i][p[i]] for i in range(n)) for p in permutations(range(n)))


def factors(m, k):
    """Labelled simple k-factors of the multigraph m, by dynamic programming over the rows."""
    n = len(m)
    state = {(0,) * n: 1}
    for r in m:
        new = defaultdict(int)
        for s, w in state.items():
            for S in combinations(range(n), k):
                v = prod(r[j] for j in S)
                if v and all(s[j] < k for j in S):
                    t = list(s)
                    for j in S:
                        t[j] += 1
                    new[tuple(t)] += v * w
        state = new
    return state.get((k,) * n, 0)


def bound(n, m, k):
    """Lower bound for the number of labelled rows when m rows are left."""
    N = Q(m, m - k) * comb(m - k, k)
    return (N * k ** k) ** n * Q(k ** k, fac(k)) ** n * Q(fac(k * n), (k * n) ** (k * n))


def balanced(m, k, left):
    """A k-factor F of m with F = 1 wherever m = left, by augmenting paths."""
    n = len(m)
    lo = [[int(x == left) for x in r] for r in m]
    hi = [[int(x > 0) for x in r] for r in m]
    F = [r[:] for r in lo]
    while True:
        i0 = next((i for i in range(n) if sum(F[i]) < k), None)
        if i0 is None:
            return F
        prev, queue, end = {("r", i0): None}, [("r", i0)], None
        for v in queue:
            if v[0] == "r":
                nxt = [("c", j) for j in range(n) if F[v[1]][j] < hi[v[1]][j]]
            else:
                if sum(F[i][v[1]] for i in range(n)) < k:
                    end = v
                    break
                nxt = [("r", i) for i in range(n) if F[i][v[1]] > lo[i][v[1]]]
            for w in nxt:
                if w not in prev:
                    prev[w] = v
                    queue.append(w)
        while prev[end] is not None:
            p = prev[end]
            if p[0] == "r":
                F[p[1]][end[1]] += 1
            else:
                F[end[1]][p[1]] -= 1
            end = p


def squares(n, k):
    """Number of n x n arrays of k-sets with every symbol k times in each line."""
    rows = [r for r in regular(n, k, 1)]
    state = {(0,) * (n * n): 1}
    for t in range(n):
        new = defaultdict(int)
        for s, w in state.items():
            for r in rows:
                x = [a + b for a, b in zip(s, sum(r, ()))]
                if max(x) <= k and min(x) + n - 1 - t >= k:
                    new[tuple(x)] += w
        state = new
    return state[(k,) * (n * n)]


if __name__ == "__main__":
    # Theorem 3.1, raised to the power c: both sides are rational
    for n, top in ((2, 3), (3, 3), (4, 2)):
        tests = 0
        for c in range(1, top * n + 1):
            for m in regular(n, c, top):
                tests += 1
                rhs = prod((Q(c, v) ** v * (1 - Q(v, c)) ** (c - v) for r in m for v in r if v), start=Q(1))
                assert support(m) ** c >= rhs
                h = -(-c // top)
                assert permanent(m) ** h <= top ** (n * h) * fac(h) ** n
        print("supported permutations and permanents, order %d, entries up to %d: %d matrices" % (n, top, tests))

    # spread choices of k groups on a cycle
    for k in range(1, 5):
        for m in range(2 * k, 11):
            sets = [s for s in combinations(range(m), k)
                    if all((b - a) % m not in (1, m - 1) for a, b in combinations(s, 2))]
            assert len(sets) == Q(m, m - k) * comb(m - k, k)
            assert all(sum(g in s for s in sets) * m == k * len(sets) for g in range(m))
    print("groups on a cycle")

    # labelled rows: residual matrices are obtained from random legal rows
    rng, tests = Random(1), 0
    for n, k in ((4, 2), (5, 2), (6, 2), (7, 2), (6, 3)):
        for _ in range(6 if n > 5 else 20):
            m = [[k] * n for _ in range(n)]
            for left in range(n, 0, -1):
                if left >= 2 * k:
                    assert factors(m, k) >= bound(n, left, k)
                    tests += 1
                rp, cp = rng.sample(range(n), n), rng.sample(range(n), n)
                F = balanced([[m[i][j] for j in cp] for i in rp], k, left)
                for a, i in enumerate(rp):
                    for b, j in enumerate(cp):
                        m[i][j] -= F[a][b]
                assert all(0 <= x <= left - 1 for r in m for x in r)
            assert not any(map(any, m))
    print("labelled rows and completions:", tests, "bounds")

    for n, k in ((2, 1), (3, 1), (3, 2), (4, 1), (4, 2), (4, 3)):
        D = squares(n, k)
        # n!-th powers clear the roots in the product of (m!)^(n/m)
        L = fac(n)
        assert Q(D * fac(k) ** (3 * n * n), k ** (2 * k * n * n)) ** L <= prod(fac(m) ** (n * k * L // m) for m in range(1, n + 1))
        print("order %d, %d symbols in a cell: %d" % (n, k, D))
    print("all checks passed")
