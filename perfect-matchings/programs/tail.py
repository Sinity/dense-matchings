"""Finite tests for Section 6 of "How many perfect matchings?". Integers and rationals only.

1. All bipartite graphs with n <= 4: the smallest violators of Hall's condition used in Lemma 6.2,
   the numbers of graphs with an isolated vertex, and the inequalities of Lemma 6.1 for them.
2. The bounds for pi_j and for the probability of the pattern in Lemma 6.2, for larger n.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, exp


def enumerate_graphs(n):
    full = (1 << n)-1
    sets = sorted(range(1, 1 << n), key=lambda s: (bin(s).count("1"), s))
    hist = [[0]*4 for _ in range(n*n+1)]            # all, isolated vertex, no perfect matching, vertex 0 isolated
    for E in range(1 << n*n):
        rows = [E >> i*n & full for i in range(n)]
        cols = [sum((rows[i] >> j & 1) << i for i in range(n)) for j in range(n)]
        ways = {0: 1}                               # number of perfect matchings, row by row
        for r in rows:
            new = {}
            for used, c in ways.items():
                for j in range(n):
                    if r >> j & 1 and not used >> j & 1:
                        new[used | 1 << j] = new.get(used | 1 << j, 0)+c
            ways = new
        X = ways.get(full, 0)
        iso = 0 in rows or 0 in cols
        h = hist[bin(E).count("1")]
        h[0] += 1
        h[1] += iso
        h[2] += X == 0
        h[3] += rows[0] == 0
        assert not iso or X == 0
        found = None
        for s in sets:
            for adj in (rows, cols):
                nb = 0
                for i in range(n):
                    if s >> i & 1:
                        nb |= adj[i]
                if bin(nb).count("1") < bin(s).count("1"):
                    found = s, adj, nb
                    break
            if found:
                break
        assert (found is None) == (X > 0)
        if found:
            s, adj, nb = found
            a = bin(s).count("1")
            assert bin(nb).count("1") == a-1 and 2*a <= n+1
            assert (a == 1) == iso
            if a > 1:
                for j in range(n):
                    if nb >> j & 1:
                        assert sum(adj[i] >> j & 1 for i in range(n) if s >> i & 1) >= 2
    N = n*n
    for j, (al, iso, zero, one) in enumerate(hist):
        assert al == comb(N, j) and one == comb(N-n, j)
        if j:
            pairs = (n*(n-1)*comb(N-2*n, j) if n > 1 else 0)+n*n*comb(N-2*n+1, j)
            assert 2*n*one-pairs <= iso <= 2*n*one and iso <= zero
    print("n =", n, "graphs", 1 << N)


def bounds():
    count = 0
    for n in (8, 12, 20, 30):
        N = n*n
        for num, den in ((1, 2), (3, 4)):           # j <= (1-delta) N
            delta = 1-num/den
            for j in range(1, N*num//den+1, max(1, N//97)):
                p = Q(j, N)
                pi = Q(comb(N-n, j), comb(N, j))
                assert pi <= (1-p)**n
                if n >= 2/delta:
                    assert float(pi) >= exp(-2/delta)*float(1-p)**n
                assert Q(comb(N-2*n+1, j), comb(N-n, j)) <= (1-p)**(n-1)
                assert Q(comb(N-2*n, j), comb(N-n, j)) <= pi
                for a in range(2, (n+1)//2+1):
                    e, q = a*(n-a+1), 2*(a-1)
                    assert e-n == (a-1)*(n-a)
                    if j >= q:
                        exact = Q(comb(N-q-e, j-q), comb(N, j))
                        assert float(exact) <= float(p)**q*float(1-p)**e*exp(8*(a-1))*(1+1e-9)
                        count += 1
    print("pattern bounds", count)


for n in range(1, 5):
    enumerate_graphs(n)
bounds()
print("ALL OK")
