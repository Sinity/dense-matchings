#!/usr/bin/env python3
# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Exact checks for Section 3 of "Perfect matchings in random graphs and in cubic graphs, and edge colourings". Standard library only, about ten seconds.

For each graph: all perfect matchings are enumerated, the cycle type of every complementary 2-factor is computed, and
3-connectivity is tested by deleting every pair of vertices.
"""
import itertools
import sys
import time
from fractions import Fraction


def check(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    assert all(len(x) == 3 for x in adj) and len(set(map(frozenset, edges))) == len(edges)
    mate = [-1] * n
    types = set()
    count = 0

    def cycle_type():
        seen = [False] * n
        t = []
        for s in range(n):
            if not seen[s]:
                length, prev, cur = 0, -1, s
                while not seen[cur]:
                    seen[cur] = True
                    length += 1
                    nxt = [w for w in adj[cur] if w != mate[cur] and w != prev and not seen[w]]
                    if not nxt:
                        break
                    prev, cur = cur, nxt[0]
                t.append(length)
        return tuple(sorted(t))

    def rec():
        nonlocal count
        v = next((i for i in range(n) if mate[i] < 0), -1)
        if v < 0:
            count += 1
            types.add(cycle_type())
            return
        for w in adj[v]:
            if mate[w] < 0:
                mate[v], mate[w] = w, v
                rec()
                mate[v] = mate[w] = -1

    rec()

    def connected(removed):
        start = next(i for i in range(n) if i not in removed)
        seen = {start}
        stack = [start]
        while stack:
            x = stack.pop()
            for w in adj[x]:
                if w not in removed and w not in seen:
                    seen.add(w)
                    stack.append(w)
        return len(seen) == n - len(removed)

    three = all(connected({a, b}) for a, b in itertools.combinations(range(n), 2))
    return count, types, three


def relabel(n, edges, drop):
    lab = {}
    for x in range(n):
        if x != drop:
            lab[x] = len(lab)
    inner = [(lab[a], lab[b]) for a, b in edges if drop not in (a, b)]
    ends = [lab[b if a == drop else a] for a, b in edges if drop in (a, b)]
    return lab, inner, ends


def bridge(H1, v1, H2, v2):
    """H1 - v1 and H2 - v2 joined through K33 minus two vertices of one class: a ~ b1, b2, b3, b_k ~ k-th neighbours."""
    n1, e1 = H1
    n2, e2 = H2
    _, i1, x = relabel(n1, e1, v1)
    _, i2, y = relabel(n2, e2, v2)
    off = n1 - 1
    edges = i1 + [(a + off, b + off) for a, b in i2]
    a = n1 + n2 - 2
    for k in range(3):
        edges += [(a, a + 1 + k), (a + 1 + k, x[k]), (a + 1 + k, y[k] + off)]
    return n1 + n2 + 2, edges


def star(H1, v1, H2, v2):
    """Star product: delete v1, v2 and join their neighbourhoods by a bijection."""
    n1, e1 = H1
    n2, e2 = H2
    _, i1, x = relabel(n1, e1, v1)
    _, i2, y = relabel(n2, e2, v2)
    off = n1 - 1
    return n1 + n2 - 2, i1 + [(a + off, b + off) for a, b in i2] + [(x[k], y[k] + off) for k in range(3)]


def substitute(G, S):
    """G[S] of Lemma 3.5: each s in S becomes K_{2,3}; s itself is kept as the vertex q_1 of its copy."""
    n, edges = G
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    for s in S:
        xs = sorted(adj[s])
        p, q2 = [n, n + 1, n + 2], n + 3
        adj += [set() for _ in range(4)]
        n += 4
        for k, x in enumerate(xs):
            adj[x].discard(s)
            adj[s].discard(x)
            adj[x].add(p[k])
            adj[p[k]].add(x)
        for k in range(3):
            for q in (s, q2):
                adj[p[k]].add(q)
                adj[q].add(p[k])
    return n, sorted({(min(a, b), max(a, b)) for a in range(n) for b in adj[a]})


def two_factor_rank(n, edges):
    """Rank over Q of the vectors marking the two cycles (+1, -1) of every 2-factor of a type (m, m) graph."""
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    mate, rows = [-1] * n, []

    def rec():
        v = next((i for i in range(n) if mate[i] < 0), None)
        if v is None:
            side, x, prev = [-1] * n, 0, -1
            while side[x] < 0:
                side[x] = 1
                nxt = [u for u in adj[x] if u != mate[x] and u != prev]
                prev, x = x, nxt[0]
            rows.append([Fraction(side[i]) for i in range(n)])
            return
        for u in adj[v]:
            if mate[u] < 0:
                mate[v], mate[u] = u, v
                rec()
                mate[v] = mate[u] = -1

    rec()
    assert all(sum(r) == 0 for r in rows)          # both cycles have n/2 vertices
    rank, M = 0, rows
    for col in range(n):
        piv = next((i for i in range(rank, len(M)) if M[i][col] != 0), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        for i in range(len(M)):
            if i != rank and M[i][col] != 0:
                f = M[i][col] / M[rank][col]
                M[i] = [a - f * b for a, b in zip(M[i], M[rank])]
        rank += 1
    return len(rows), rank


def catalan_mod8():
    c = 1
    out = {}
    for k in range(1, 2 ** 14):
        c = c * 2 * (2 * k - 1) // (k + 1)
        if (k + 1) & k == 0:
            out[k] = c % 8
        else:
            assert c % 2 == 0
    return out


def y_graph(m, steps):
    edges = []
    for i in range(m):
        for j, s in enumerate(steps):
            edges += [(i, m * (j + 1) + i), (m * (j + 1) + i, m * (j + 1) + (i + s) % m)]
    return 4 * m, edges


K4 = (4, list(itertools.combinations(range(4), 2)))
K33 = (6, [(a, 3 + b) for a in range(3) for b in range(3)])
PETERSEN = (10, [(i, (i + 1) % 5) for i in range(5)] + [(i, 5 + i) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)])
HEAWOOD = (14, [(i, (i + 1) % 14) for i in range(14)] + [(i, (i + 5) % 14) for i in range(0, 14, 2)])
COXETER = y_graph(7, (1, 2, 3))
COX_K33 = star(COXETER, 0, K33, 0)   # vertex 27 onwards lies in the K33 part


def graph6(n, edges):
    e = {(min(a, b), max(a, b)) for a, b in edges}
    bits = [1 if (i, j) in e else 0 for j in range(1, n) for i in range(j)]
    bits += [0] * (-len(bits) % 6)
    return chr(n + 63) + "".join(chr(63 + int("".join(map(str, bits[k:k + 6])), 2)) for k in range(0, len(bits), 6))


def main():
    if "--g6" in sys.argv:          # the two graphs of type (9, 13), for comparison with the census at 22 vertices
        for S in ((1, 4, 5), (0, 2, 9)):
            print(graph6(*substitute(PETERSEN, S)))
        return
    start = time.time()
    cases = [
        ("Petersen", PETERSEN, (5, 5)),
        ("Heawood", HEAWOOD, (14,)),
        ("Coxeter", COXETER, (14, 14)),
        ("Coxeter * K33", COX_K33, (14, 18)),
        ("Petersen | Petersen", bridge(PETERSEN, 0, PETERSEN, 0), (5, 5, 12)),
        ("Petersen | K4", bridge(PETERSEN, 0, K4, 0), (5, 11)),
        ("Coxeter | K4", bridge(COXETER, 0, K4, 0), (14, 20)),
        ("Coxeter | Petersen", bridge(COXETER, 0, PETERSEN, 0), (5, 14, 21)),
        ("Coxeter | Coxeter", bridge(COXETER, 0, COXETER, 0), (14, 14, 30)),
        ("(Coxeter * K33) | Coxeter", bridge(COX_K33, 30, COXETER, 0), (14, 14, 34)),
    ]
    for m in (3, 5, 7, 9, 11, 13):
        cases.append((f"Y_{m}", y_graph(m, (1, 1, 1)), (4 * m,)))
    # Petersen: outer cycle 0..4, spokes i ~ 5+i, inner pentagram; {0, 2, 8, 9} is independent
    I = (0, 2, 8, 9)
    J = tuple(v for v in range(10) if v not in I)
    cases += [
        ("P[neighbours of 0]", substitute(PETERSEN, (1, 4, 5)), (9, 13)),
        ("P[0, 2, 9]", substitute(PETERSEN, (0, 2, 9)), (9, 13)),
        ("P[I]", substitute(PETERSEN, I), (13, 13)),
        ("P[J]", substitute(PETERSEN, J), (17, 17)),
        ("P[I][I]", substitute(substitute(PETERSEN, I), I), (21, 21)),
        ("P[I][J]", substitute(substitute(PETERSEN, I), J), (25, 25)),
    ]
    for name, (n, edges), want in cases:
        count, types, three = check(n, edges)
        assert types == {want} and three, (name, types, three)
        extra = ""
        if name.startswith("Y_"):
            m = n // 4
            assert count == 2 ** m - 2
            extra = " = 2^m - 2"
        print(f"{name:28s} n={n:3d}  perfect matchings {count:5d}{extra:10s} every 2-factor has type {want}, 3-connected")
    for m in (4, 6, 8):
        count, types, three = check(*y_graph(m, (1, 1, 1)))
        assert len(types) > 1
        print(f"Y_{m} (even m) has several 2-factor types, e.g. {sorted(types)[:3]}")
    adjp = {frozenset(e) for e in PETERSEN[1]}
    for T in itertools.combinations(range(10), 2):
        count, types, three = check(*substitute(PETERSEN, T))
        assert types == {(5, 13), (9, 9)} and three
    independent = 0
    for T in itertools.combinations(range(10), 3):
        count, types, three = check(*substitute(PETERSEN, T))
        indep = not any(frozenset(e) in adjp for e in itertools.combinations(T, 2))
        independent += indep
        assert three and (types == {(9, 13)}) == indep and (indep or types == {(5, 17), (9, 13)})
    assert independent == 30
    print("P[S]: types (5,13) and (9,9) for all 45 pairs; type (9,13) for the 30 independent triples, (5,17) and (9,13) otherwise")
    assert sorted(v for v in range(10) if frozenset((0, v)) in adjp) == [1, 4, 5]
    for T in (I, (0, 2, 9), (1, 4, 5)):
        assert not any(frozenset(e) in adjp for e in itertools.combinations(T, 2))
    assert not any(all(frozenset((w, t)) in adjp for t in (0, 2, 9)) for w in range(10))
    print("I = {0, 2, 8, 9} and {1, 4, 5} = N(0) are independent; {0, 2, 9} is independent with no common neighbour")
    c, hits = 1, []
    for k in range(1, 6001):
        c = c * 2 * (2 * k - 1) // (k + 1)
        if c % 56 == 14:
            hits.append(k)
    assert hits[:8] == [4, 19, 32, 33, 35, 39, 67, 79] and len(hits) == 53
    print("C_k = 14 mod 56 for k = 4, 19, 32, 33, 35, 39, 67, 79 and 45 further k <= 6000")
    res = catalan_mod8()
    assert all(v == 5 for k, v in res.items() if k >= 3) and res[1] == 1
    print("C_k is even unless k = 2^a - 1, and C_{2^a - 1} = 5 mod 8 for 2 <= a <= 14")
    nf, rank = two_factor_rank(*COXETER)
    assert (nf, rank) == (84, 27)
    print("Coxeter graph: 84 2-factors, the +-1 cycle vectors have rank 27")
    print("seconds:", round(time.time() - start))


if __name__ == "__main__":
    main()
