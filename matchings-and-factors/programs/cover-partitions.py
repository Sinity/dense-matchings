#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Checks for Section 4 of "Perfect matchings in random graphs and in cubic graphs, and edge colourings" (MO 221562).
Standard library plus nauty-genbg on the PATH.  About a minute.

1. The constants: A_d, B_d, the Gurvits gain 81/16, 16d/(81 A_d) < 1, A_d/B_d < 1 for d >= 4, 3^39 2^16 < 4^39.
2. Exhaustive over connected r-regular bipartite graphs (genbg -c): Gurvits' bound pm >= r^m prod G(min(i, r)),
   Theorem 4.1 (H and F bounds) for d = 3, 4, the nullity bound l <= 2 + 16(m-3)/39 and H <= 3 2^(l-1) for d = 3.
"""
import subprocess, sys
from fractions import Fraction
from math import factorial, lgamma, log, prod


def G(j):
    return Fraction(1) if j == 1 else Fraction(j - 1, j) ** (j - 1)


def constants():
    assert 2 * (G(1) * G(2) / G(3) ** 2) == Fraction(81, 16)
    for d in range(2, 201):
        B = Fraction(factorial(d) ** 2, d ** d)
        assert prod(r * G(r) for r in range(2, d + 1)) == B
        if d >= 3:
            logA = lgamma(d) / (d - 1)                                  # log A_d, A_d = ((d-1)!)^(1/(d-1))
            assert log(16 * d / 81) < logA
            if d >= 4:
                assert logA < 2 * lgamma(d + 1) - d * log(d)            # A_d < B_d
    assert 3 ** 39 * 2 ** 16 < 4 ** 39
    print("constants: B_d = prod r G(r), gain 81/16, 16d/(81 A_d) < 1 (d <= 200), A_d < B_d (4 <= d <= 200), 3^39 2^16 < 4^39")


def graphs(m, r):
    out = subprocess.run(["nauty-genbg", "-cq", f"-d{r}:{r}", f"-D{r}:{r}", str(m), str(m)],
                         capture_output=True, text=True, check=True).stdout.split()
    for line in out:
        b = [c - 63 for c in line.encode()]
        n, bits = b[0], []
        for x in b[1:]:
            bits += [(x >> k) & 1 for k in range(5, -1, -1)]
        nb = [set() for _ in range(m)]
        k = 0
        for j in range(1, n):
            for i in range(j):
                if bits[k] and i < m <= j:
                    nb[i].add(j - m)
                k += 1
        yield [sorted(s) for s in nb]


def perm_count(nb, m):
    f = {0: 1}
    for x in range(m):
        g = {}
        for mask, v in f.items():
            for y in nb[x]:
                if not mask >> y & 1:
                    g[mask | 1 << y] = g.get(mask | 1 << y, 0) + v
        f = g
    return f.get((1 << m) - 1, 0)


def count_H(nb, m, d):
    rows = [[x for x in range(m) if y in nb[x]] for y in range(m)]
    col = [-1] * m

    def rec(y):
        if y == m:
            return 1
        tot = 0
        for c in range(d):
            if all(col[z] != c for x in rows[y] for z in nb[x] if z != y):
                col[y] = c
                tot += rec(y + 1)
                col[y] = -1
        return tot
    return rec(0)


def count_F(nb, m, d):
    edges = [(x, y) for x in range(m) for y in nb[x]]
    ux, uy = [0] * m, [0] * m

    def rec(i):
        if i == len(edges):
            return 1
        x, y = edges[i]
        tot = 0
        for c in range(d):
            bit = 1 << c
            if not (ux[x] & bit or uy[y] & bit):
                ux[x] |= bit; uy[y] |= bit
                tot += rec(i + 1)
                ux[x] ^= bit; uy[y] ^= bit
        return tot
    return rec(0)


def nullity(nb, m):
    p = 2 ** 61 - 1            # rank over Q of a 0/1 matrix equals its rank mod p unless p divides a minor; minors here are < p
    M = [[1 if y in nb[x] else 0 for y in range(m)] for x in range(m)]
    r = 0
    for c in range(m):
        piv = next((i for i in range(r, m) if M[i][c] % p), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], p - 2, p)
        for i in range(m):
            if i != r and M[i][c] % p:
                f = M[i][c] * inv % p
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r])]
        r += 1
    return m - r


def main():
    constants()
    for r in (2, 3, 4):
        for m in range(r, 9 if r < 4 else 8):
            for nb in graphs(m, r):
                pm = perm_count(nb, m)
                assert pm >= r ** m * prod(G(min(i, r)) for i in range(1, m + 1))
    print("Gurvits' bound holds on all connected 2-, 3-regular graphs with m <= 8 and 4-regular with m <= 7")
    for d, top in ((3, 9), (4, 7)):
        A = factorial(d - 1) ** (1 / (d - 1))
        B = factorial(d) ** 2 / d ** d
        for m in range(d, top + 1):
            worst, cnt = 0.0, 0
            for nb in graphs(m, d):
                cnt += 1
                H, F = count_H(nb, m, d), count_F(nb, m, d)
                assert H <= (d / A) * A ** m * (1 + 1e-9) and F >= 81 / 16 * B ** m * (1 - 1e-9)
                if d == 3:
                    l = nullity(nb, m)
                    assert H == 0 or H <= 3 * 2 ** (l - 1)
                worst = max(worst, H / F)
            print(f"d={d} m={m}: {cnt} connected graphs, Theorem 4.1 bounds hold, max H/F = {worst:.4f}")
    print("  m  graphs  max nullity  bound 2 + 16(m-3)/39")
    for m in range(3, 13):
        worst, cnt = 0, 0
        for nb in graphs(m, 3):
            cnt += 1
            worst = max(worst, nullity(nb, m))
        assert worst <= 2 + Fraction(16, 39) * (m - 3)
        print(f"  {m:2d}  {cnt:6d}  {worst:5d}        {float(2 + Fraction(16, 39) * (m - 3)):.3f}")


if __name__ == "__main__":
    main()
