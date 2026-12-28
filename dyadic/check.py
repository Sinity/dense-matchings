"""Check the row-conditioning identity directly, using exact rationals."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations
from math import comb, factorial, prod

def moments(n,K):
    mass=[Q(1)]
    for k in K:
        theta=Q(n-k,k*(n-1))
        mass=[a*(1-theta)+b*theta for a,b in zip(mass+[0],[0]+mass)]
    return sum(p*Q(n**j*factorial(n-j),factorial(n)) for j,p in enumerate(mass))

def majorant(n):
    return sum(Q(j-1,n*factorial(j))*Q(2*n,n-1)**j for j in range(2,n+1))

def check(n):
    ps=[sum(1<<(i*n+j) for i,j in enumerate(p)) for p in permutations(range(n))]
    row=[((1<<n)-1)<<(i*n) for i in range(n)]
    by=defaultdict(lambda:[0,0,0])
    hits=0
    for A in range(1<<(n*n)):
        P=sum(A&t==t for t in ps)
        # b=6/5, a=3/2
        test=any(5*P>=6*2**m and 2*P<=3*2**m for m in range(factorial(n).bit_length()))
        if P:
            unit=1<<(P.bit_length()-1)
            assert test==(Q(6,5)<=Q(P,unit)<=Q(3,2))
        hits+=test
        K=tuple((A&r).bit_count() for r in row)
        if min(K):
            a=by[K]
            a[0]+=1
            a[1]+=P
            a[2]+=P**2
    assert len(by)==n**n
    for K,(size,total,squares) in by.items():
        assert size==prod(comb(n,k) for k in K)
        M=Q(factorial(n)*prod(K),n**n)
        assert total==M*size
        assert squares==moments(n,K)*M**2*size
        if 3*min(K)>=n:assert moments(n,K)-1<=majorant(n)
    print(n,len(by),'profiles',hits,'interval hits out of',1<<(n*n))

for n in (2,3,4):check(n)
for n in (5,10,20,50,100):
    assert 0<=moments(n,[(n+2)//3]*n)-1<=majorant(n)
print('row subset checks passed')
