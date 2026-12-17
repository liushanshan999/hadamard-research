"""Symmetric sign columns via monochromatic paths and the mod-eight filter."""
from collections import Counter
from hashlib import sha256
from itertools import product
from math import factorial
from pathlib import Path
from random import Random
import json


def paths(p):
    r=p//2
    order=[[min(t*j%p,-t*j%p)-1 for j in range(1,r+1)] for t in range(1,r+1)]
    assert all(sorted(a)==list(range(r)) and a[0]==i for i,a in enumerate(order))
    edges=[list(zip(a,a[1:])) for a in order]
    mult=Counter(tuple(sorted(e)) for line in edges for e in line)
    assert len(mult)==r*(r-1)//2 and set(mult.values())=={2}
    return edges


def analyse(c,edges):
    same=[[e for e in line if c[e[0]]==c[e[1]]] for line in edges]
    neg=[1-(len(line)&1) for line in same]
    defects=[]
    for k,line in enumerate(same):
        diff=sum(neg[i]^neg[j] for i,j in line)
        d=len(line)
        delta=(d+1)//2-diff
        assert delta%2==(d+d*(d-1)//2+diff)%2
        defects.append(delta)
    return neg,defects


def signs(c,neg):
    return tuple(sorted(sum(((x==j)^n)<<i for i,(x,n) in enumerate(zip(c,neg)))
                        for j in range(4)))


def exact(w,p):
    r=p//2
    words=[sum((1<<i)+(1<<(p-i)) for i in range(1,r+1) if s>>(i-1)&1) for s in w]
    mask=(1<<p)-1
    return [p-sum((x^((x<<t|x>>(p-t))&mask)).bit_count() for x in words)//2
            for t in range(1,r+1)]


def colours(n):
    v=[0]*n
    def rec(k,m):
        if k==n:
            yield v,m
            return
        for i in range(min(4,m+1)):
            v[k]=i
            yield from rec(k+1,max(m,i+1))
    yield from rec(1,1)


def census(p,expected):
    edges=paths(p)
    r=len(edges)
    stats=Counter()
    result=[]
    for c,m in colours(r):
        mult=24//factorial(4-m)
        stats['canonical']+=1
        stats['labelled']+=mult
        neg,z=analyse(c,edges)
        if stats['canonical']%211==1:
            assert exact(signs(c,neg),p)==[4*x for x in z]
        if any(x%2 for x in z):
            continue
        stats['div8']+=1
        stats['div8_labelled']+=mult
        w=signs(c,neg)
        assert exact(w,p)==[4*x for x in z]
        if any(z):
            continue
        stats['exact_labelled']+=mult
        result.append(w)
    assert stats['labelled']==4**r and sorted(result)==sorted(map(tuple,expected))
    print(p,stats,len(result),flush=True)
    return dict(p=p,counts=stats,indices=sorted(result))


def quadratic(p):
    edges=paths(p)
    r=len(edges)
    rng=Random(p)
    for _ in range(8):
        bits=[rng.randrange(2) for _ in range(r)]
        vals=[]
        for x in range(1<<(r-1)):
            c=[bits[i]+2*(x>>i&1) for i in range(r)]
            _,z=analyse(c,edges)
            vals.append(sum((a%2)<<i for i,a in enumerate(z)))
        for j in range(r-1):
            for i in range(len(vals)):
                if i>>j&1:
                    vals[i]^=vals[i^(1<<j)]
        assert all(not x or i.bit_count()<=2 for i,x in enumerate(vals))
    return dict(p=p,choices=8,points=8*(1<<(r-1)))


def large(p):
    edges=paths(p)
    rng=Random(p)
    for _ in range(12):
        c=[rng.randrange(4) for _ in edges]
        neg,z=analyse(c,edges)
        assert exact(signs(c,neg),p)==[4*x for x in z]
    return dict(p=p,trials=12)


if __name__=='__main__':
    assert __debug__
    file=Path(__file__).with_name('parity_moments.json')
    expected=json.loads(file.read_text('utf8'))['census']
    data=dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
              reference=sha256(file.read_bytes()).hexdigest(),
              tests=[census(x['p'],x['indices']) for x in expected],
              quadratic=[quadratic(p) for p in (11,13,17,19,23)],large=large(863))
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
