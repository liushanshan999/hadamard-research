"""Recount actual V4 x C5 projections, without spectral signatures."""
from collections import defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
from pathlib import Path
import json


@cache
def options(n,twist):
    b = min(range(-43,44,2),key=lambda x:abs(4*x-n))
    a = n-3*b
    assert abs(a-b) in (0,2)
    def candidates(t,first):
        bound = 2936 if first else 2936//3
        for y in range(-43,44,2):
            for z in ([y] if twist else range(-43,44,2)):
                x = t-2*y-2*z
                v = (x,y,z,z,y)
                if abs(x)>43 or sum(i*i for i in v)>bound:
                    continue
                if first and (x%12 not in (5,7) or not y%3 or not z%3):
                    continue
                if first and not twist and (y%12 not in (5,7) or z%12 not in (5,7)):
                    continue
                yield v
    out = defaultdict(list)
    for u,v in product(candidates(a,True),candidates(b,False)):
        e = sum(x*x+3*y*y for x,y in zip(u,v))
        if e>2936:
            continue
        r = sum(u[i]*u[(i+1)%5]+3*v[i]*v[(i+1)%5] for i in range(5))
        s = 2*sum(x*y+y*y for x,y in zip(u,v))
        t = sum(u[i]*v[(i+1)%5]+v[i]*u[(i+1)%5]+2*v[i]*v[(i+1)%5] for i in range(5))
        if e+3*s>3452 or e-s>2764:
            continue
        out[e,r,s,t].append((u,v))
    return out


def pairs(ns,twist):
    a,b,c,d = [options(n,twist) for n in ns]
    left = defaultdict(list)
    for x,y in product(a,b):
        left[tuple(i+j for i,j in zip(x,y))].append((x,y))
    for p,q in product(c,d):
        key = tuple(g-i-j for g,i,j in zip((2936,-516,172,172),p,q))
        for x,y in left.get(key,()):
            yield from product(a[x],b[y],c[p],d[q])


def verify(ns,v,twist):
    rows = [(a,b,b,b) for a,b in v]
    assert tuple(sum(map(sum,m)) for m in rows)==ns
    for j,k in product(range(4),range(5)):
        target = 172 if j else -516 if k else 2936
        assert sum(m[i][u]*m[i^j][(u+k)%5] for m in rows
                   for i,u in product(range(4),range(5)))==target
    if not twist:
        # All noncentral z's pair. At the z=0 slice the product of the
        # sixteen signs must reverse between the origin and any other point.
        for k in range(5):
            neg = sum((43-l[k])//2 for m in rows for l in m)
            assert neg%2==(k==0)


def solve():
    assert __debug__
    cases = []
    for twist in (False,True):
        count = 0
        for ns in combinations_with_replacement(range(0,60,2),4):
            if sum(n*n for n in ns)!=3452:
                continue
            data = list(pairs(ns,twist))
            assert len(set(data))==len(data)
            for v in data:
                verify(ns,v,twist)
            if data:
                cases.append(dict(twist=twist,totals=ns,count=len(data),tables=data))
                print(twist,ns,len(data),flush=True)
            count += len(data)
        assert count==(11 if twist else 218)
    return dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),cases=cases)


if __name__=='__main__':
    result = solve()
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
