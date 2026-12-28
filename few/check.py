"""Small exact checks for the capped graph estimates. Only integers in the inequalities."""
from itertools import permutations
from math import comb

def B(h,m):
    return sum(comb(h,j) for j in range(min(m,h)+1))

def check(n):
    N=n*n
    ps=[sum(1<<(i*n+j) for i,j in enumerate(p)) for p in permutations(range(n))]
    row=[((1<<n)-1)<<(i*n) for i in range(n)]
    col=[sum(1<<(j+i*n) for i in range(n)) for j in range(n)]
    # Edge count, isolated first vertex, two opposite isolates, any isolate,
    # no perfect matching, at most n matchings.
    totals=[[0]*6 for _ in range(N+1)]
    for E in range(1<<N):
        k=E.bit_count()
        pm=sum(E&mask==mask for mask in ps)
        iso=any(not E&mask for mask in row+col)
        stats=(1,not E&row[0],not E&(row[0]|col[0]),iso,pm==0,pm<=n)
        assert not iso or pm==0
        totals[k]=[x+y for x,y in zip(totals[k],stats)]
    running=[0]*6
    for m,vs in enumerate(totals):
        running=[x+y for x,y in zip(running,vs)]
        allg,one,two,anyiso,zero,few=running
        assert (allg,one,two)==(B(N,m),B(N-n,m),B(N-2*n+1,m))
        assert 2*n*one-comb(2*n,2)*two<=anyiso<=2*n*one
        assert anyiso<=zero<=few
        if n>=3 and m==N:
            assert anyiso<zero<few
    print(n, running)

def estimate(n):
    N=n*n
    for m in range(N+1):
        for P in range(n,N//2+1):
            # Stronger discrete form of (1). Bound each j term separately,
            # with (1-m/(2N))^(P-n) ahead of the sum.
            u=(2*N)**(P-n)
            v=(2*N-m)**(P-n)*B(N-n,m)
            for j in range(min(m,P)+1):
                assert u*B(N-P,m-j)<=v
                u*=N
                v*=4*m
    print(n,'counting bound passed')

for n in range(1,5): check(n)
for n in range(2,9): estimate(n)
