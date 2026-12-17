"""Fixed-space obstruction for cyclic self-dual codes, and period tests."""
from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement, product
from math import isqrt, gcd
from pathlib import Path
import json


def planes(p):
    assert all(p%d for d in range(2,isqrt(p)+1)) and p%4==3
    root = {i*i%p:i for i in range(p//2+1)}
    for a,b in combinations_with_replacement(range(p//2+1),2):
        c = root.get((-1-a*a-b*b)%p,-1)
        if c>=b:
            yield 1,a,b,c


def representative(w,p):
    def normalized(t):
        inv = pow(t,-1,p)
        return tuple(sorted(min(x*inv%p,-x*inv%p) for x in w))
    return min(normalized(t) for t in w if t)


def shortest(w,p):
    # The first coefficient is one. For each tail, choose the shorter
    # residue with the required parity in the first coordinate.
    i = w.index(1)
    a,b,c = w[:i]+w[i+1:]
    best = p*p
    witness = None
    def near(limit):
        yield 0
        h = 1
        while h*h<min(limit,best):
            yield h
            yield -h
            h += 1
    for x in near(best):
        for y in near(best-x*x):
            v = x*x+y*y
            if v>=best:
                continue
            for z in near(best-v):
                t = (-a*x-b*y-c*z)%p
                if (t+x+y+z)%2==0:
                    t -= p
                n = v+z*z+t*t
                if n<best:
                    best = n
                    u = (x,y,z)
                    witness = u[:i]+(t,)+u[i:]
    assert witness and best%2 and sum(x*x for x in witness)==best
    assert sum(x*y for x,y in zip(w,witness))%p==0
    return best,witness


def confirm(w,p,bound):
    # Meet in the middle, retaining the best pair for every parity/residue.
    r = isqrt(bound)
    def pairs(a,b):
        out = {}
        for x,y in product(range(-r,r+1),repeat=2):
            h = x*x+y*y
            if h<=bound:
                k = ((a*x+b*y)%p,h%2)
                out[k] = min(h,out.get(k,bound+1))
        return out
    left,right = pairs(*w[:2]),pairs(*w[2:])
    return min(v+right.get((-i%p,1-j),bound+1) for (i,j),v in left.items())


def fixed(p):
    weights = Counter(representative(w,p) for w in planes(p))
    hist = Counter()
    worst = 0
    cases = []
    for w in sorted(weights):
        n,z = shortest(w,p)
        assert confirm(w,p,n)==n
        hist[n]+=1
        if n>worst:
            worst = n
            cases = []
        if n==worst:
            cases.append(dict(normal=w,odd=z))
    print(p,sum(weights.values()),len(weights),worst,cases[:3],flush=True)
    return dict(p=p,normalized=sum(weights.values()),classes=len(weights),
                min_counts=sorted(hist.items()),maximum=worst,worst=cases)


def samples(m):
    mask = (1<<m)-1
    assert m%2
    ac = {}
    for w in range(1<<m):
        v = tuple(m-2*(w^((w<<j | w>>(m-j))&mask)).bit_count() for j in range(1,m+1))
        ac[w]=v
    hist = Counter()
    if m<=5:
        rows = combinations_with_replacement(ac,4)
    else:
        # Repeated period-three solutions and all full-period binary rows
        # up to permutations of the blocks and equal autocorrelations.
        rows = combinations_with_replacement(dict(zip(ac.values(),ac)).values(),4)
    for words in rows:
        g = tuple(map(sum,zip(*(ac[w] for w in words))))
        if any(z%m for z in g):
            continue
        period = next(t for t in range(1,m+1) if all((w<<t | w>>(m-t))&mask==w for w in words))
        assert all(z==4*m*(t%period==0) for t,z in enumerate(g,1))
        assert sum((m-2*w.bit_count())**2 for w in words)==4*m*m//period
        hist[period]+=1
    print('periods',m,hist,flush=True)
    return dict(m=m,weighting='words' if m<=5 else 'autocorrelations',periods=sorted(hist.items()))


if __name__=='__main__':
    assert __debug__
    results = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
                   fixed=[fixed(p) for p in (7,11,19,23,47,863)],
                   periods=[samples(m) for m in (3,5,7,9)])
    Path(__file__).with_suffix('.json').write_text(json.dumps(results,indent=2)+'\n',encoding='utf8')
