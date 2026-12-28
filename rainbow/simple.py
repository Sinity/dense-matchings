"""Generate simple regular counterexamples and replay the supplied one."""
from collections import Counter, defaultdict
from pathlib import Path
import sys

def build(n,a,m):
    q=n+1-2*a
    assert a>=1 and 1<=q<=m<=a*q
    # row order A,I,B' and column order A',I,B
    edges=[]
    slots=0
    for z in range(m):
        for j in range(a):
            if z<q and z+j*q<m:
                u,v=a-1+z,a+z
            else:
                u,v=slots%(a-1),a+q+slots%(a-1)
                slots+=1
            edges.extend([(j,u,z),(v,n-a+j,z)])
        for i in range(q):
            if i!=z%q:
                edges.append((a+i,a-1+i,z))
    assert slots==(a-1)*m
    return sorted(edges)

def degrees(n,m,E):
    assert len(E)==n*m==len(set(E))
    for j,N in enumerate([n,n,m]):
        assert Counter(e[j] for e in E)=={i:n*m//N for i in range(N)}

def all_projections(E,n):
    # No block assumptions. Enumerate all row-column permutations.
    table=defaultdict(set)
    for x,y,z in E: table[x,y].add(z)
    def visit(x,used,lists):
        if x==n:
            yield lists
            return
        for y in range(n):
            if y not in used and (x,y) in table:
                yield from visit(x+1,used|{y},lists+[table[x,y]])
    return visit(0,set(),[])

def verify(E):
    degrees(14,27,E)
    count=0
    for lists in all_projections(E,14):
        assert any(len(s)==1 and lists.count(s)>1 for s in lists)
        count+=1
    assert count>0
    print(len(E),'distinct triples,',count,'supported permutations, each repeats a forced color')
    # Greedy after dropping one row. Backtrack with all triples if necessary.
    def find(x,cols,colors,W):
        if x==14: return W
        for r,y,z in E:
            if x==r and y not in cols and z not in colors:
                result=find(x+1,cols|{y},colors|{z},W+[(x,y,z)])
                if result: return result
    W=find(1,set(),set(),[])
    assert set(W)<=set(E) and all(len(set(c))==13 for c in zip(*W))
    print('matching of 13',W)

if __name__=='__main__':
    p=Path('14-14-27.tsv')
    if '--generate' in sys.argv:
        p.write_text(''.join('%s\t%s\t%s\n'%e for e in build(14,3,27)))
    E=[tuple(map(int,l.split())) for l in p.read_text().splitlines()]
    verify(E)
    assert E==build(14,3,27)
    tested=0
    for n in range(1,33):
        for a in range(1,n//2+1):
            q=n+1-2*a
            for m in range(q,a*q+1):
                degrees(n,m,build(n,a,m))
                tested+=1
    print(tested,'parameter triples passed degree and simplicity checks')
