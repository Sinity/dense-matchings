"""Finite tests for Section 4.3 of "How many perfect matchings?". Standard library only, under a second.

1. On random K33-free graphs the three inequalities of the proof hold exactly as written (floating point with margin).
2. Brown's graph on F_p^3: K33-free for p <= 5, the codegrees of all pairs lie in {0, 1, p-1, p+1} for p <= 7, the
   nontrivial eigenvalues (character sums over the sphere) are at most 2p in absolute value for p <= 13, and sampled
   triples of neighbours mostly have a second common neighbour.
No proof depends on this program.
"""
import itertools
import math
import random


def random_k33_free(n, rng, tries):
    adj = [set() for _ in range(n)]
    for _ in range(tries):
        x, y = rng.sample(range(n), 2)
        if y in adj[x]:
            continue
        adj[x].add(y)
        adj[y].add(x)
        if k33_through(adj, x, y):
            adj[x].discard(y)
            adj[y].discard(x)
    return adj


def k33_through(adj, x, y):
    """Is there a K33 using the edge xy?  Side A contains x, side B contains y."""
    for b in itertools.combinations(sorted(adj[x] - {y}), 2):
        B = (y, *b)
        common = adj[B[0]] & adj[B[1]] & adj[B[2]]
        if x in common and len(common - {x}) >= 2:
            return True
    return False


def proof_inequalities(adj):
    n = len(adj)
    deg = [len(s) for s in adj]
    d = sum(deg) / n
    b = (n - 1) ** (2 / 3)
    total_deficit = 0.0
    for v in range(n):
        c = [len(adj[v] & adj[u]) for u in range(n) if u != v]
        pos = [max(x - 2, 0) for x in c]
        assert sum(x ** 3 for x in pos) <= 6 * sum(math.comb(x, 3) for x in c) <= 6 * math.comb(deg[v], 3) <= deg[v] ** 3
        deficit = b * deg[v] - sum(pos)
        assert deficit >= -1e-9
        total_deficit += deficit
        assert sum(x * x for x in c) <= (n - 1) ** (1 / 3) * deg[v] ** 2 + 4 * b * deg[v] + 4 * (n - 1) + 1e-9
        assert sum(c) == sum(deg[x] - 1 for x in adj[v])
    lhs = sum(x * x for x in deg)
    assert lhs <= n * d + 2 * n * (n - 1) + b * n * d - total_deficit + 1e-6
    return d


def brown(p):
    squares = {x * x % p for x in range(1, p)}
    a = next(a for a in range(1, p) if (-a) % p not in squares)
    pts = list(itertools.product(range(p), repeat=3))
    index = {q: i for i, q in enumerate(pts)}
    sphere = [s for s in pts if (s[0] * s[1] - s[2] * s[2] - a) % p == 0]
    nbr = [set() for _ in pts]
    for i, (x, y, z) in enumerate(pts):
        for dx, dy, dz in sphere:
            nbr[i].add(index[((x + dx) % p, (y + dy) % p, (z + dz) % p)])
    return pts, sphere, nbr


def main():
    rng = random.Random(410663)
    k33 = [set(range(3, 6)) if v < 3 else set(range(3)) for v in range(6)]
    assert k33_through(k33, 0, 3)
    for n in (12, 16, 20, 24):
        for _ in range(3):
            adj = random_k33_free(n, rng, 6 * n * n)
            d = proof_inequalities(adj)
        print(f"random K33-free graphs on {n} vertices: proof inequalities hold (last mean degree {d:.2f})")
    for p in (3, 5, 7, 11, 13):
        pts, sphere, nbr = brown(p)
        n = len(pts)
        assert {len(s) for s in nbr} == {p * (p - 1)}
        if p <= 5:
            for x, y in itertools.combinations(range(n), 2):
                if y in nbr[x]:
                    assert not k33_through(nbr, x, y)
        if p <= 7:
            codeg = {len(nbr[v] & nbr[u]) for v, u in itertools.combinations(range(n), 2)}
            assert codeg <= {0, 1, p - 1, p + 1}
        lam = max(abs(sum(math.cos(2 * math.pi * ((t[0] * s[0] + t[1] * s[1] + t[2] * s[2]) % p) / p) for s in sphere))
                  for t in itertools.product(range(p), repeat=3) if t != (0, 0, 0))
        assert lam <= 2 * p
        good = 0
        for _ in range(300):
            v = rng.randrange(n)
            t = rng.sample(sorted(nbr[v]), 3)
            common = nbr[t[0]] & nbr[t[1]] & nbr[t[2]]
            assert v in common and len(common) <= 2
            good += len(common) == 2
        print(f"Brown p={p:2d}: N={n:5d}, degree {p * (p - 1):3d}, largest nontrivial |eigenvalue| {lam:6.2f} <= 2p, "
              f"sampled neighbour triples with a second common neighbour {good / 300:.2f}")


if __name__ == "__main__":
    main()
