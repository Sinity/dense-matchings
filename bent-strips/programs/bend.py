#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Finite checks for Section 2 of "Domino tilings of bent strips and Latin squares with several symbols in a cell". Standard library only."""
import random
from functools import lru_cache
from itertools import combinations
from math import asinh, cos, cosh, exp, log, log1p, pi, sin, sqrt


def count(cells):
    """Number of domino tilings by direct recursion."""
    @lru_cache(None)
    def f(c):
        if not c:
            return 1
        x, y = min(c)
        return sum(f(c - {(x, y), d}) for d in ((x + 1, y), (x, y + 1)) if d in c)
    return f(frozenset(cells))


def rect(x0, x1, y0, y1):
    return {(x, y) for x in range(x0, x1 + 1) for y in range(y0, y1 + 1)}


def path(m):
    return [2 * cos(pi * j / (m + 1)) for j in range(1, m // 2 + 1)], \
           [4 / (m + 1) * sin(pi * j / (m + 1)) ** 2 for j in range(1, m // 2 + 1)]


def h(k, t):
    v = 0.0
    for _ in range(k):
        v = 1 / (t + v)
    return v


def det(M):
    M, d = [r[:] for r in M], 1.0
    for i in range(len(M)):
        k = max(range(i, len(M)), key=lambda r: abs(M[r][i]))
        if k != i:
            M[i], M[k], d = M[k], M[i], -d
        d *= M[i][i]
        for r in range(i + 1, len(M)):
            f = M[r][i] / M[i][i]
            if f:
                M[r] = [x - f * y for x, y in zip(M[r], M[i])]
    return d


def factor(p, q, a, b):
    """The determinant of Theorem 2.2."""
    t, v = path(q)
    s, w = path(p)
    D = [x * h(a, x) / (1 + h(a, x) * h(p, x)) for x in t]
    E = [x * h(b, x) / (1 + h(b, x) * h(q, x)) for x in s]
    W = [[sqrt(v[i] * w[j]) / (t[i] ** 2 + s[j] ** 2) for j in range(len(s))] for i in range(len(t))]
    G = [[D[i] * sum(W[i][j] * E[j] * W[k][j] for j in range(len(s))) for k in range(len(t))] for i in range(len(t))]
    return det([[(i == k) - G[i][k] for k in range(len(t))] for i in range(len(t))])


def square_ratio(N):
    """Z(L_n) / Z(I_n) for N = 2n, with det(1 - B^2) = det(1 - B) det(1 + B)."""
    t, v = path(N)
    d = [x * h(N, x) / (1 + h(N, x) ** 2) for x in t]
    B = [[sqrt(d[i] * d[k] * v[i] * v[k]) / (t[i] ** 2 + t[k] ** 2) for k in range(N // 2)] for i in range(N // 2)]
    r = det([[(i == k) - B[i][k] for k in range(N // 2)] for i in range(N // 2)]) * \
        det([[(i == k) + B[i][k] for k in range(N // 2)] for i in range(N // 2)])
    for x in t:
        a = -2 * asinh(x / 2)
        r *= exp(2 * log1p(exp(a * (2 * N + 1))) - log1p(exp(a * (N + 1))) - log1p(exp(a * (3 * N + 1))))
    return r


def no_holes(R):
    xs, ys = [x for x, _ in R], [y for _, y in R]
    box = rect(min(xs) - 1, max(xs) + 1, min(ys) - 1, max(ys) + 1)
    seen, stack = {(min(xs) - 1, min(ys) - 1)}, [(min(xs) - 1, min(ys) - 1)]
    while stack:
        x, y = stack.pop()
        for c in rect(x - 1, x + 1, y - 1, y + 1):
            if c in box and c not in R and c not in seen:
                seen.add(c)
                stack.append(c)
    return len(seen) + len(R) == len(box)


def white_notch(R):
    for x, y in {(x + a, y + b) for x, y in R for a in (0, -1) for b in (0, -1)}:
        out = [c for c in rect(x, x + 1, y, y + 1) if c not in R]
        if len(out) == 1 and sum(out[0]) % 2:
            return True
    return False


def chains(k):
    """Chains of k squares up to symmetry: first step right, first turn up, no further contacts."""
    out, steps = [], [(1, 0), (0, 1), (-1, 0), (0, -1)]

    def grow(P, turned):
        if len(P) == k:
            out.append(P)
            return
        for dx, dy in steps:
            c = (P[-1][0] + dx, P[-1][1] + dy)
            if c in P or (not turned and (dx, dy) not in steps[:2]):
                continue
            if sum((c[0] + a, c[1] + b) in P for a, b in steps) == 1:
                grow(P + [c], turned or dy != 0)
    grow([(0, 0), (1, 0)], False)
    return out


def transfer(N):
    """States: sets of sites of a side that are matched to the previous square."""
    sq = rect(0, N - 1, 0, N - 1)
    states = [X for k in range(N + 1) for X in combinations(range(N), k) if sum((-1) ** x for x in X) == 0]
    T = [[count(sq - {(0, y) for y in X} - {(N - 1, y) for y in Y}) for Y in states] for X in states]
    C = [[0 if X and Y and X[0] == Y[0] == 0 else count(sq - {(0, y) for y in X} - {(x, 0) for x in Y})
          for Y in states] for X in states]
    J = [states.index(tuple(sorted(N - 1 - x for x in X))) for X in states]
    return T, C, J


def chain_count(P, T, C, J):
    v = T[0]
    d = [(b[0] - a[0], b[1] - a[1]) for a, b in zip(P, P[1:])]
    for e, f in zip(d, d[1:]):
        turn = e[0] * f[1] - e[1] * f[0]
        if turn > 0:
            v = [v[i] for i in J]
        v = [sum(x * y for x, y in zip(row, v)) for row in (C if turn else T)]
        if turn > 0:
            v = [v[i] for i in J]
    return sum(x * y for x, y in zip(T[0], v))


if __name__ == "__main__":
    # Theorem 2.2 against direct counts
    for p, q, a, b in ((2, 2, 1, 1), (2, 2, 2, 2), (2, 2, 3, 1), (2, 4, 1, 2), (4, 2, 3, 3), (4, 4, 1, 3), (4, 4, 4, 4), (4, 6, 3, 2)):
        S, A, B = rect(1, p, 1, q), rect(1 - a, 0, 1, q), rect(1, p, 1 - b, 0)
        x = count(S | A | B) * count(S) / (count(S | A) * count(S | B))
        assert abs(x - factor(p, q, a, b)) < 1e-9 and x < 1
    print("Theorem 2.2: 8 shapes agree with direct counts")
    # the numbers of Taylor in the comments to the question
    L = [12, 128832, 1524023326720, 19791909372130292011008, 281712534342378705290655154554535936]
    I = [13, 145601, 1765722581057, 23333526083922816720025, 336575314603876110364700686838155709]
    assert all(abs(square_ratio(2 * n) - L[n - 1] / I[n - 1]) < 1e-10 for n in range(1, 6))
    for n in (1, 2, 5, 20, 80, 160):
        r = square_ratio(2 * n)
        print("n = %d: ratio %.4f, times n^(1/18) %.4f" % (n, r, r * n ** (1 / 18)))
    # the integral in Theorem 2.3
    step = 1e-3
    s = sum(log(1 - 0.25 / cosh(k * step) ** 2) for k in range(-40000, 40001)) * step
    assert abs(-s / pi ** 2 - 1 / 18) < 1e-9
    # Lemma 2.5 for random arms
    random.seed(1)
    done = strict = 0
    while done < 1500:
        p, q, b, k = random.choice((2, 4)), random.choice((2, 3, 4)), random.randint(1, 3), random.randint(0, 9)
        S, A = rect(1, p, 1, q), rect(0, 0, 1, q)
        for _ in range(k):
            x, y = random.choice(sorted(A))
            dx, dy = random.choice(((1, 0), (-1, 0), (0, 1), (0, -1)))
            if x + dx < 0 or (x + dx == 0 and y + dy > 0):
                A.add((x + dx, y + dy))
        B, C = rect(1, p, 1 - b, 0), rect(p + 1, p + b, 1, q)
        if white_notch(S | A) or not no_holes(S | A | B) or not no_holes(S | A | C):
            continue
        a, z = count(S | A), count(S)
        if a == 0:
            continue
        done += 1
        assert z * count(S | A | B) < a * count(S | B)
        assert z * count(S | A | C) >= a * count(S | C)
    print("Lemma 2.5: %d random cases" % done)
    # an arm that winds around S, all notches black, B below S
    S, A = rect(1, 2, 1, 2), rect(-3, 0, 1, 2) | rect(-3, -2, 3, 7) | rect(-1, 5, 6, 7) | rect(4, 5, 0, 5)
    B = rect(1, 2, -3, 0)
    assert not white_notch(S | A | B) and no_holes(S | A | B) and len(S | A | B) == 56
    assert count(S) * count(S | A | B) < count(S | A) * count(S | B) and count(S | A | B) < count(rect(1, 2, 1, 28))
    S, A = rect(1, 4, 1, 4), {(0, 2), (0, 3)}
    assert count(S | A | rect(1, 4, 0, 0)) == 120 and count(S | A | rect(5, 5, 1, 4)) == 107
    # all chains of squares, also with notches of both colours
    for N, K in ((2, 10), (4, 10), (6, 8)):
        T, C, J = transfer(N)
        for P in chains(4) if N == 2 else chains(3):
            assert chain_count(P, T, C, J) == count({(N * x + i, N * y + j) for x, y in P for i in range(N) for j in range(N)})
        number = 0
        for k in range(3, K + 1):
            line = chain_count([(i, 0) for i in range(k)], T, C, J)
            for P in chains(k):
                if any(y for _, y in P):
                    number += 1
                    assert chain_count(P, T, C, J) < line
        print("squares of side %d: %d bent chains with at most %d squares, all below the rectangle" % (N, number, K))
    print("all checks passed")
