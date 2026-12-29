# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Checks for "Which submatrices detect tripartite hypergraphs?". Standard library only, exact arithmetic."""
from fractions import Fraction
from itertools import combinations, product


def det(M):
    if not M:
        return 1
    return sum((-1) ** j * M[0][j] * det([row[:j] + row[j + 1:] for row in M[1:]]) for j in range(len(M)) if M[0][j])


def matrix(H):
    """Incidence matrix. H is a list of edges, an edge is a set of vertices."""
    return [[int(v in e) for e in H] for v in sorted(set().union(*H))]


def colouring(rows, r):
    """Colour the rows such that the ones of every column have different colours, or return None."""
    n = len(rows)
    clash = [[j for j in range(i) if any(x and y for x, y in zip(rows[i], rows[j]))] for i in range(n)]
    c = []

    def go(i):
        if i == n:
            return True
        for g in range(min(r, max(c, default=-1) + 2)):
            if all(c[j] != g for j in clash[i]):
                c.append(g)
                if go(i + 1):
                    return True
                c.pop()
        return False

    return list(c) if go(0) else None


def values(A):
    """The absolute values of the subdeterminants of every order."""
    n, m = len(A), len(A[0])
    return {k: sorted({abs(det([[A[i][j] for j in C] for i in R])) for R in combinations(range(n), k)
                       for C in combinations(range(m), k)}) for k in range(1, min(n, m) + 1)}


def small(r):
    return [set(range(r + 1)) - {e} for e in range(3)]


def large(r, k):
    """The odd cycle of length 2k+1 with k disjoint edges replaced by r-1 parallel edges; stars as edges."""
    H = [set() for _ in range(2 * k + 1)]
    for j in range(k + 1):                          # simple edges
        for v in (2 * j, (2 * j + 1) % (2 * k + 1)):
            H[v].add(("x", j))
    for j in range(k):                              # parallel edges
        for v in (2 * j + 1, 2 * j + 2):
            H[v] |= {("a", j, t) for t in range(r - 1)}
    H[0] |= {("z", t) for t in range(r - 2)}
    return H


def hypergraphs(r, q):
    """All r-uniform hypergraphs with q labelled edges and unlabelled vertices, as lists of rows (repeated edges allowed)."""
    types = sorted((t for t in product((0, 1), repeat=q) if any(t)), reverse=True)

    def go(i, room, rows):
        if not any(room):
            yield list(rows)
            return
        if i == len(types):
            return
        t = types[i]
        top = min(room[e] for e in range(q) if t[e])
        if t.index(1) > 0 and any(room[e] for e in range(t.index(1))):
            return                                  # an earlier edge can no longer be filled
        for n in range(top, -1, -1):
            yield from go(i + 1, [room[e] - n * t[e] for e in range(q)], rows + [t] * n)

    yield from go(0, [r] * q, [])


# 1. The example with r+1 vertices and three edges.
for r in range(3, 8):
    A = matrix(small(r))
    assert all(sum(col) == r for col in zip(*A)) and colouring(A, r) is None and len(A) == r + 1
    assert all(colouring([A[i] for i in R], r) for R in combinations(range(r + 1), r))
question = [{4, 5, 3}, {4, 2, 6}, {1, 5, 6}]
assert colouring(matrix(question), 3)
assert values(matrix(question)) == {1: [0, 1], 2: [0, 1], 3: [0, 1, 2]}
assert values(matrix(small(3))) == {1: [0, 1], 2: [0, 1], 3: [1, 2]}
print("example with r+1 vertices and three edges: r = 3..7")

# Fractional covers and matchings of the example for r = 3, for arbitrary weights.
A = matrix(small(3))
rows = [(tuple(col), 1) for col in zip(*A)] + [(tuple(int(i == j) for j in range(4)), 0) for i in range(4)]


def solve(eqs, n):
    M = [[Fraction(x) for x in a] + [Fraction(b)] for a, b in eqs]
    for i in range(n):
        p = next((j for j in range(i, n) if M[j][i]), None)
        if p is None:
            return None
        M[i], M[p] = M[p], M[i]
        M[i] = [x / M[i][i] for x in M[i]]
        for j in range(n):
            if j != i:
                M[j] = [x - M[j][i] * y for x, y in zip(M[j], M[i])]
    return tuple(M[i][n] for i in range(n))


def vertices(ineqs, n):
    """Vertices of the polyhedron of all x with a.x >= b."""
    out = set()
    for S in combinations(ineqs, n):
        x = solve(S, n)
        if x and all(sum(p * q for p, q in zip(a, x)) >= b for a, b in ineqs):
            out.add(x)
    return out


covers = vertices(rows, 4)
fractional = [x for x in covers if any(y.denominator > 1 for y in x)]
half = Fraction(1, 2)
assert fractional == [(half, half, half, 0)] and matrix(small(3))[3] == [1, 1, 1]
assert all(x in covers for x in [(1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0)])     # their mean is 4/3 of the fractional cover
matchings = vertices([(tuple(-x for x in row), -1) for row in A] + [(tuple(int(i == j) for j in range(3)), 0) for i in range(3)], 3)
assert all(y.denominator == 1 for x in matchings for y in x)
print("covers and matchings of the example")

# 2. The large examples: r k + 1 vertices in two edges, 2k+1 edges; all are needed.
for r, k in [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (5, 1), (5, 2), (6, 1)]:
    A = matrix(large(r, k))
    assert len(A[0]) == 2 * k + 1 and all(sum(col) == r for col in zip(*A)) and colouring(A, r) is None
    core = [row for row in A if sum(row) == 2]
    assert len(core) == r * k + 1 and len(A) == len(core) + r - 2
    for i in range(len(A)):
        assert (colouring(A[:i] + A[i + 1:], r) is None) == (sum(A[i]) == 1)
    for j in range(2 * k + 1):
        assert colouring([row[:j] + row[j + 1:] for row in A], r)
print("large examples: every proper submatrix of the core can be coloured")

# 3. The bound r[q/2]+1 for all hypergraphs with few edges, and the largest number of rows that is needed.
for r, q in [(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (5, 3), (6, 3)]:
    count = bad = most = 0
    for H in hypergraphs(r, q):
        count += 1
        core = [t for t in H if sum(t) >= 2]
        if colouring(core, r) is None:
            bad += 1
            p = next(p for p in range(1, len(core) + 1) if any(colouring(R, r) is None for R in combinations(core, p)))
            most = max(most, p)
    assert most <= r * (q // 2) + 1 and (q % 2 == 0 or most == r * (q // 2) + 1)
    print(f"r={r} q={q}: {count} hypergraphs, {bad} not {r}-partite, at most {most} rows needed, bound {r * (q // 2) + 1}")

# 4. Every nonsingular square submatrix of the disjoint union of the example with a tripartite hypergraph can be coloured.
T = [{"a", "b", "c"}, {"a", "d", "e"}]
A = matrix([{str(v) for v in e} for e in small(3)] + T)
assert colouring(A, 3) is None
n = 0
for k in range(1, 6):
    for R in combinations(range(len(A)), k):
        for C in combinations(range(5), k):
            M = [[A[i][j] for j in C] for i in R]
            if det(M):
                n += 1
                assert colouring(M, 3)
square = next(R for R in combinations(range(len(A)), 5) if colouring([A[i] for i in R], 3) is None)
print(f"disjoint union: {n} nonsingular square submatrices can be coloured, the singular one with rows {square} cannot")
print("all checks passed")
