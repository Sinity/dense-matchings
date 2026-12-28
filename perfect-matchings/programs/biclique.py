"""Finite tests for Section 4 of "How many perfect matchings?", in integer arithmetic."""
from itertools import combinations, product
from functools import lru_cache
from math import factorial, lcm

def small(n):
    N = 2*n
    pairs = list(combinations(range(N),2))
    peak = total = 0
    for mask in range(1 << len(pairs)):
        A = [0]*N
        for z,(i,j) in enumerate(pairs):
            if mask >> z & 1:
                A[i] |= 1 << j
                A[j] |= 1 << i
        if any((x&y&z).bit_count() >= 3 for x,y,z in combinations(A,3)):
            continue
        total += 1
        for i,s in enumerate(A):
            counts = [(s&t).bit_count() for j,t in enumerate(A) if j!=i]
            assert sum(max(0,c-2)**3 for c in counts)<=s.bit_count()**3

        @lru_cache(None)
        def pm(t):
            if not t:
                return 1
            i = t.bit_length()-1
            u = t ^ (1<<i)
            return sum(pm(u^(1<<j)) for j in range(i) if u & A[i] & (1<<j))

        @lru_cache(None)
        def per(rows,cols):
            if not rows:
                return 1
            i = rows.bit_length()-1
            return sum(per(rows^(1<<i),cols^(1<<j)) for j in range(N)
                       if cols & A[i] & (1<<j))

        full = (1<<N)-1
        count = pm(full)
        if count:
            peak = max(peak,count)
            v = per(full,full)
            assert count**2 <= v
            deg = [s.bit_count() for s in A]
            d = lcm(*deg)
            bound = 1
            for k in deg:
                bound *= factorial(k)**(d//k)
            assert v**d <= bound
            assert sum(per(u,full^u) for u in range(full+1) if u.bit_count()==n)==count*2**n
    print(N,total,peak)
    return peak

def sphere(p):
    # Translation makes one of the three centres zero.
    sq = {j*j%p for j in range(p)}
    a = next(i for i in range(1,p) if -i%p not in sq)
    U = list(product(range(p),repeat=3))
    S = [(x,y,z) for x,y,z in U if (x*y-z*z)%p==a]
    assert len(S)==p*(p-1)
    def common(u,v,w):
        return sum(1<<j for j,(x,y,z) in enumerate(S)
                   if ((x-u)*(y-v)-(z-w)**2)%p==a)
    masks = [common(*r) for r in U[1:]]
    max_pair = max(x.bit_count() for x in masks)
    max_triple = max((x&y).bit_count() for x,y in combinations(masks,2))
    assert max_pair<=p+2 and max_triple<=2
    print(p,len(S),max_pair,max_triple)

if __name__ == '__main__':
    assert [small(i) for i in range(1,4)]==[1,3,8]
    for p in (3,5,7,11,13):
        sphere(p)
    print('ALL OK')
