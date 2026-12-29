# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Construct dense matrices and run finite checks. Python 3.10+.

build(N) returns the rows as masks. In order from the low bit up,
the columns are z_1,...,z_L, then the original columns m,...,0.
Column expansion recomputes the permanent without using the
minor identities or the triangular structure.
"""
from functools import cache, lru_cache
from itertools import permutations
from math import comb, factorial
from random import Random


@lru_cache(maxsize=60000)
def expand(rows):
    """Expand first column, grouping equal remaining neighborhoods."""
    if not rows:
        return 1
    if not rows[0]:
        return 0
    reduced = tuple(x >> 1 for x in rows)  # preserves weak order
    total = 0
    j = 0
    while j < len(rows):
        i = j
        j += 1
        while j < len(rows) and rows[j] == rows[i]:
            j += 1
        if rows[i] & 1:
            total += (j-i) * expand(reduced[:i] + reduced[i+1:])
    return total


def permanent(rows):
    assert all(0 <= x < (1 << len(rows)) for x in rows)
    return expand(tuple(sorted(rows)))


def path(k):
    return [comb(k-i, i) for i in range(k//2+1)]


def minors(m):
    # Direct convolution of path rook numbers. No gap recurrence.
    fact = [(-1)**i * factorial(m-i) for i in range(m+1)]
    return [sum(x*y*fact[a+b] for a, x in enumerate(path(2*i))
                for b, y in enumerate(path(2*m-2*i))) for i in range(m+1)]


def core(m):
    # Old columns run from m to 0 in increasing bit order.
    return [((2**(m+1)-1) ^ (3 << i)) for i in range(m)]


@cache
def table(m):
    p = minors(m)
    assert p == p[::-1]
    d = [p[0]] + [p[i+1]-p[i] for i in range(m//2)]
    if m >= 4:
        assert factorial(m-2) <= 2*p[0] <= 2*factorial(m)
        assert d[-2:] == [1, 1]
    for i, gap in enumerate(d[1:]):
        q = m-1-2*i
        assert gap == sum((-1)**j * x * factorial(q-j)
                          for j, x in enumerate(path(2*q-1)))
        assert 0 < gap <= factorial(q)
        if q >= 3:
            assert factorial(q-2) <= 2*gap
    c = [(x-1)//y for x, y in zip(d, d[1:])]
    B = sum(a*b for a, b in zip(c, p))
    if m >= 4:
        assert max(c) <= 2*m**4 and p[0] <= B <= m**5*factorial(m)
    return p, d, c, B


def weights(N):
    if N < 6:
        return 0, [N]
    # Enumerate ALL candidates consistent with the proved factorial cutoff.
    m = max(j for j in range(4, s(N)+3, 2) if table(j)[3] <= N)
    p, d, reserved, B = table(m)
    extra, rem = divmod(N-B, p[0])
    moves = [extra]
    for i in range(m//2):
        take, rem = divmod(rem, d[i+1])
        assert take <= reserved[i]
        moves.append(take)
    w = [inflow + initial - outflow for initial, inflow, outflow in
         zip(reserved + [0], moves, moves[1:] + [0])]
    assert rem == 0 and min(w) >= 0 and max(w) < 2*(m+2)**9
    assert sum(x*y for x, y in zip(w, p)) == N
    return m, w


def build(N):
    if N == 1:
        return [1]
    m, w = weights(N)
    L = max(w).bit_length()
    rows = [r << L for r in core(m)]
    for a in range(L+1):
        inside = sum(1 << (b-1) for b in range(1, L+1) if b >= a)
        exits = sum(1 << (L+m-i) for i, v in enumerate(w)
                    if a and (v >> (a-1)) % 2)
        assert inside & exits == 0
        rows.append(inside | exits)
    t = len(rows)
    E = sum(r.bit_count() for r in rows)
    assert E == m*(m-1)+L*(L+3)//2+sum(v.bit_count() for v in w)
    # Floor log is a stricter test here.
    logfloor = s(N).bit_length()-1
    assert s(N) <= t <= s(N)+22*logfloor
    assert t*t-E <= 41*t*logfloor
    return rows


def s(N):
    y = a = 1
    while a < N:
        y += 1
        a *= y
    return y


def check_expansion():
    rng = Random(72)
    for n in range(1, 8):
        for _ in range(50):
            rows = [rng.randrange(2**n) for _ in range(n)]
            assert permanent(rows) == sum(
                all((x >> y) & 1 for x, y in zip(rows, perm))
                for perm in permutations(range(n)))
    print("350 random expansion checks against permutation enumeration")


def check_translations():
    # Match the two individual transfers in BGM Lemma 6.1 to the path formulas.
    # At a=0 only test the algebraic extension. The shorter path is empty.
    def avoid(m, a, b=0):
        return sum((-1)**(u+v)*factorial(m-u-v)*x*y
                   for u, x in enumerate(path(a)) for v, y in enumerate(path(b)))

    count = 0
    for m in range(4, 65, 2):
        for a in range(0, m, 2):
            b, q = 2*m-a, m-a-1
            t = [avoid(m, a+z, b-z) for z in range(3)]
            assert t[1]-t[0] == avoid(q, 2*q)
            assert t[2]-t[1] == avoid(q-1, 2*q-2)
            assert t[2]-t[0] == avoid(q, 2*q-1)
            count += 1
    print(count, "two-step comparisons")


def check_tables():
    for m in range(4, 65, 2):
        p = table(m)[0]
        if m <= 16:
            for i, pi in enumerate(p):
                # Force a chosen deletion by appending a unit row.
                assert permanent(core(m)+[1 << (m-i)]) == pi
        # The nearest parity countercheck deliberately uses odd order.
        odd = minors(m-1)
        assert odd[m//2-1] == odd[m//2-2]
    assert weights(4096) == (6, [21, 8, 10, 0])
    print("path and reserves m=4,6,...,64; direct minors through 16; odd control 3..63")


def check_blocks():
    cases = set(range(1, 10001))
    cases.update(2**a for a in range(56))
    rng = Random(273408)
    for m in range(4, 17, 2):
        B = table(m)[3]
        cases.update((B-1, B, B+1))
        cases.update(rng.randrange(B, table(m+2)[3]) for _ in range(5))
        p0 = table(m)[0][0]
        cases.update([B+p0-1, B+p0, B+p0+1])
    max_size = 0
    for N in sorted(cases):
        rows = build(N)
        assert permanent(rows) == N, (N, len(rows))
        max_size = max(max_size, len(rows))
    print("direct assembled permanents", len(cases), "largest order", max_size,
          "largest target", max(cases))


def check_prefixes():
    def block(a):
        if a == 0:
            return []
        return build(2**a)

    stages = [[block(3+j), block(3-(j+1)//2), block(3-j//2)] for j in range(7)]
    size = 1+max(sum(map(len, stage)) for stage in stages)
    checked = 0
    rng = Random(60684)
    heights = []
    for blocks in stages:
        heights.append(sum(len(b)**2 for b in blocks))
        pad = size-sum(map(len, blocks))
        rows, positions = [], []
        for b in blocks + [[1]]*pad:
            end = len(rows)+len(b)
            offset = len(rows)
            for mask in b:
                positions.extend((len(rows), j) for j in range(end, size))
                rows.append(mask << offset)
        assert 2*len(positions) == size**2-heights[-1]-pad
        rng.shuffle(positions)
        assert permanent(rows) == 512
        checked += 1
        edges = sum(r.bit_count() for r in rows)
        for i, j in positions:
            rows[i] |= 1 << j
            edges += 1
            assert sum(r.bit_count() for r in rows) == edges
            assert permanent(rows) == 512
            checked += 1
    print("n=9 k=3 t=", size, "prefixes incl. starts", checked, "H", heights)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_expansion()
    check_translations()
    check_tables()
    check_blocks()
    check_prefixes()
