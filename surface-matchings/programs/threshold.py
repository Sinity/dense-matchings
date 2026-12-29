# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Finite checks for the permanent threshold and complete bipartite rotations."""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from math import factorial, prod, isqrt


def threshold(t, edges):
    excess = max(0, edges - t * (t + 1) // 2)
    s = (1 + isqrt(1 + 8 * excess)) // 2
    r = excess - s * (s - 1) // 2
    assert 1 <= s <= t and 0 <= r < s
    return s, r, factorial(s) * (r + 1)


def degree_bound(degrees):
    return prod(max(1, d - i) for i, d in enumerate(sorted(degrees)))


def permanent(rows):
    counts = {0: 1}
    for row in rows:
        nxt = Counter()
        for used, count in counts.items():
            free = row & ~used
            while free:
                bit = free & -free
                nxt[used | bit] += count
                free ^= bit
        counts = nxt
    return counts[(1 << len(rows)) - 1]


def matrices():
    total = 0
    for t in range(1, 5):
        minimum = {}
        maximum = {}
        perm_masks = [sum(1 << (i*t + j) for i, j in enumerate(p))
                      for p in permutations(range(t))]
        for matrix in range(1 << (t*t)):
            p = sum(matrix & mask == mask for mask in perm_masks)
            if not p:
                continue
            total += 1
            e = matrix.bit_count()
            degrees = [((matrix >> (i*t)) & ((1 << t)-1)).bit_count()
                       for i in range(t)]
            assert p >= degree_bound(degrees) >= threshold(t, e)[2]
            minimum[e] = min(p, minimum.get(e, p))
            maximum[p] = max(e, maximum.get(p, 0))
        assert minimum == {e: threshold(t, e)[2] for e in range(t, t*t+1)}
        if t == 4:
            assert maximum[5] == 11 and max(maximum[p] for p in range(1, 6)) == 12
    print("positive matrices (all binary matrices through order 4)", total)


def lists_and_witnesses():
    lists = examples = 0
    for t in range(1, 11):
        for d in combinations_with_replacement(range(1, t+1), t):
            lists += 1
            assert degree_bound(d) >= threshold(t, sum(d))[2]
        for e in range(t, t*t+1):
            s, r, value = threshold(t, e)
            if e < t * (t+1) // 2:
                rows = [1 << i for i in range(t)]
                for i, j in [(i, j) for i in range(t) for j in range(i+1, t)][:e-t]:
                    rows[i] |= 1 << j
            else:
                rows = [((1 << t)-1) ^ ((1 << (0 if i < s else i))-1)
                        for i in range(t)]
                if r:
                    rows[s] |= (1 << r) - 1
            assert sum(x.bit_count() for x in rows) == e
            assert permanent(rows) == value
            assert 2*e <= t*t + s*s + 2*t
            assert e * 2 <= t*t + 2*t*s
            examples += 1
    print("sorted lists and threshold witnesses through order 10", lists, examples)


def rotations():
    total = 0
    for a, b in product(range(2, 17, 2), repeat=2):
        darts = set(product((0, 1), range(a), range(b)))
        faces = 0
        while darts:
            start = d = next(iter(darts))
            for _ in range(4):
                darts.remove(d)
                side, i, j = d
                if side == 0:  # row to column
                    d = (1, (i + (-1)**j) % a, j)
                else:
                    d = (0, i, (j + (-1)**i) % b)
            assert d == start
            faces += 1
        assert faces * 2 == a*b
        assert 2*(2 - (a+b-a*b+faces)) == (a-2)*(b-2)
        total += 1
    print("even complete bipartite rotations through 16 by 16", total)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    matrices()
    lists_and_witnesses()
    rotations()
