"""Finite tests for Section 5 of "How many perfect matchings?": a filter on all ordered
partitions of eight points into four pairs, and the collision bound (5.1) at 36 pairs (k,t)."""
from itertools import combinations
from collections import Counter
import random

def splits(X,k,t):
    if k==1:
        yield (X,)
        return
    for A in combinations(sorted(X),t):
        a=frozenset(A)
        for tail in splits(X-a,k-1,t):
            yield (a,)+tail

def smoke():
    rng=random.Random(28)
    k,t,m=4,2,10
    # 0,1,3 is NOT average-free for 3 inputs. Use only 0 and 1.
    allowed=[0,1]
    pool=list(splits(frozenset(range(k*t)),k,t))
    peak=0
    for _ in range(120):
        h=[rng.randrange(m) for _ in range(k*t)]
        offset=[rng.randrange(m) for _ in range(k-1)]
        offset.append(-sum(h)-sum(offset))
        eligible=[set() for _ in range(k)]
        for i in range(k):
            for U in combinations(range(k*t),t):
                if (offset[i]+sum(h[j] for j in U))%m in {
                    ((1 if i<k-1 else 1-k)*b)%m for b in allowed}:
                    eligible[i].add(frozenset(U))
        valid=[p for p in pool if all(u in E for u,E in zip(p,eligible))]
        freq=Counter((i,u) for p in valid for i,u in enumerate(p))
        iso=[p for p in valid if all(freq[i,u]==1 for i,u in enumerate(p))]
        keep=[{p[i] for p in iso} for i in range(k)]
        assert iso==[p for p in pool if all(u in E for u,E in zip(p,keep))]
        peak=max(peak,len(iso))
    assert peak>=3
    print('120 filters on',len(pool),'ordered partitions, max isolated',peak)

def bound():
    """Exact integer check for the union bound, using the ceiling of the root."""
    from math import factorial
    from fractions import Fraction
    for k in range(3, 21):
        for t in (32 * (2*k).bit_length(), 256):
            f = factorial(t)
            D = [factorial(b*t) // f**b for b in range(k)]
            u = 4*k*D[-1]
            lo, hi = 0, 1 << ((u.bit_length()+k-3)//(k-2))
            while hi-lo>1:
                x = (lo+hi)//2
                if x**(k-2) < u:
                    lo = x
                else:
                    hi = x
            from math import comb
            assert lo**(k-2) < u <= hi**(k-2)
            assert sum(Fraction(comb(k,b)*D[b],hi**(b-1)) for b in range(2,k)) < Fraction(1,2)
    print("36 exact collision bounds passed")

if __name__ == "__main__":
    smoke()
    bound()
    print('ALL OK')
