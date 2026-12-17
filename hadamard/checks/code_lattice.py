"""Exact independent checks of the odd-minimum test and its one-layer refinement."""
from collections import Counter
from itertools import product
from math import isqrt
from pathlib import Path
import json


def dot(u, v):
    return sum(i*j for i,j in zip(u,v,strict=True))


def transpose(a):
    return list(zip(*a,strict=True))


def gram(a, weight):
    return all(dot(u,v)==weight*(i==j) for i,u in enumerate(a) for j,v in enumerate(a))


def paley_graph(p):
    q=4*p-1
    assert all(q%j for j in range(2,isqrt(q)+1)) and q%4==3
    sq={j*j%q for j in range(1,q)}
    h=[[1]*(q+1)]+[[1]+[1 if (x-y)%q in sq else -1 for y in range(q)] for x in range(q)]
    assert gram(h,q+1)
    m=2*p
    for i in range(m):
        j,k=next((j,k) for k in range(i,q+1) for j in range(i,q+1) if h[j][k]%p)
        h[j],h[i]=h[i],h[j]
        for row in h:
            row[i],row[k]=row[k],row[i]
        c=pow(h[i][i],-1,p)
        h[i]=[c*u%p for u in h[i]]
        for j in range(q+1):
            if j!=i:
                h[j]=[(v-h[j][i]*u)%p for v,u in zip(h[j],h[i])]
    assert all(not any(row) for row in h[m:])
    assert all(h[i][j]==(i==j) for i,j in product(range(m),repeat=2))
    return [r[m:] for r in h[:m]]


def patterns(n,bound):
    if not n:
        yield (),0
        return
    r=isqrt(bound)
    for j in range(-r,r+1):
        for rest,weight in patterns(n-1,bound-j*j):
            yield (j,)+rest,weight+j*j


def count_lifts(p,a):
    # For p=5 this detects norm 5, 10 and 15. For p=3 it detects 3 and 6.
    limit=max(2*p,p*(p-2))
    out=Counter()
    m=len(a)
    for reverse,cols in enumerate((transpose(a),[[-x for x in row] for row in a])):
        # A*A^T=-I makes -A^T the inverse. Count ties only from the first side.
        for u,w in patterns(m,limit//2):
            r=[dot(u,b)%p for b in cols]
            e=sum(min(x,p-x)**2 for x in r)
            if e+w>limit:
                continue
            hist=Counter({0:1})
            for x in r:
                next_hist=Counter()
                for j in range(-isqrt(limit),isqrt(limit)+1):
                    if j%p!=x:
                        continue
                    for v,c in hist.items():
                        if v+j*j+w<=limit:
                            next_hist[v+j*j]+=c
                hist=next_hist
            for v,c in hist.items():
                if w+reverse<=v:
                    out[w+v]+=c
    assert out[0]==1 and all(k%p==0 for k in out)
    return dict(sorted(out.items()))


def sign_rows(p,a):
    cols=transpose(a)
    rows=[]
    for rest in product([-1,1],repeat=len(a)-1):
        u=(1,)+rest
        v=tuple((dot(u,b)+p//2)%p-p//2 for b in cols)
        if all(abs(x)==1 for x in v):
            rows.append(u+v)
    return rows


def check(p,a):
    assert p in (3,5) and len(a)==2*p
    assert all((dot(u,v)+(i==j))%p==0 for i,u in enumerate(a) for j,v in enumerate(a))
    hist=count_lifts(p,a)
    rows=sign_rows(p,a)
    n=4*p
    assert hist.get(p,0)==0 and gram(rows,n)
    h=len(rows)
    if p==5:
        assert hist.get(15,0)==(n-h)*2**(n-12)
        assert hist[10]==2*n*(n-1)-4*(n-h)*(n-12)
    if h==n:
        assert gram(transpose(rows),n)
    return dict(modulus=p,graph=a,integer_lifts=hist,rows=h,signs=rows,
                both_grams=(n==h),zero_lift_included=True)


def solve():
    v=[1]*9+[2]
    twist=[[(2*(i==j)+2*x*y)%5 for j,y in enumerate(v)] for i,x in enumerate(v)]
    a3=[[0,1,1,1,1,1],[1,0,1,-1,-1,1],[1,1,0,1,-1,-1],
        [1,-1,1,0,1,-1],[1,-1,-1,1,0,1],[1,1,-1,-1,1,0]]
    out=[check(3,a3),check(5,paley_graph(5)),check(5,twist)]
    assert [r['rows'] for r in out]==[12,20,2]
    return out


if __name__=='__main__':
    assert __debug__
    cases=solve()
    Path(__file__).with_suffix('.json').write_text(json.dumps(cases,indent=2)+'\n',encoding='utf8')
    for row in cases:
        print(row['modulus'],row['integer_lifts'],row['rows'])
