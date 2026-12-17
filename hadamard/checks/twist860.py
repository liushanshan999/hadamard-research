"""Orbit parity obstructions on the y=0 layer of the twisted Klein core."""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import json


def orbit(x):
    return tuple(sorted({x*s%43 for s in (1,6,36)}))


blocks = sorted({orbit(x) for x in range(1,43) if min(orbit(x)) < min(orbit(-x))})
assert len(blocks)==7
slot = {s*x%43:i for i,b in enumerate(blocks) for x in b for s in (-1,1)}
assert len(slot)==42


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def corr(a):
    return tuple(sum(x*a[j-h] for j,x in enumerate(a)) for h in [0]+[b[0] for b in blocks])


def unfold(w):
    return [w>>7&1]+[w>>slot[j]&1 for j in range(1,43)]


@cache
def signature(w):
    return tuple(z%4 for z in corr(unfold(w)))


@cache
def choices(a,b):
    u,v = (43-a)//2,(43-b)//2
    assert u%6 in (0,1)
    fixed = (u+v)%2
    cap_a,cap_b = u//6,v//2
    out = Counter()
    # For each orbit the three b signs are cycled. Count the distinct
    # sign choices with prescribed a count, b count and resulting parity.
    dp = Counter({(0,0,0):1})
    for j in range(7):
        nd = Counter()
        for (x,y,w),c in dp.items():
            for i,k in product(range(2),range(4)):
                if x+i<=cap_a and y+k<=cap_b:
                    nd[x+i,y+k,w|(((i+k)%2)<<j)]+=c*(1 if k in (0,3) else 3)
        dp=nd
    for (x,y,w),c in dp.items():
        if (x,y)==(cap_a,cap_b):
            out[w | (fixed<<7)] = c
    return out


def combine(a,b):
    return tuple((x+y)%4 for x,y in zip(a,b))


def sample(table):
    opts = [choices(u[0],v[0]) for u,v in table]
    goal = (863%4,)+(0,)*7
    right = defaultdict(list)
    for z,w in product(*opts[2:]):
        h = combine(signature(z),signature(w))
        right[tuple((a-b)%4 for a,b in zip(goal,h))].append((z,w))
    stats = Counter()
    example = None
    for x,y in product(*opts[:2]):
        key = combine(signature(x),signature(y))
        for z,w in right.get(key,()):
            words = x,y,z,w
            assert x^y^z^w==128
            stats['patterns']+=1
            stats['assignments']+=opts[0][x]*opts[1][y]*opts[2][z]*opts[3][w]
            if example is None:
                example = words
    if example is not None:
        rows = [unfold(w) for w in example]
        for h in range(43):
            assert (sum(dot(row,row[h:]+row[:h]) for row in rows)-863*(h==0))%4==0
    return dict(counts=list(map(len,opts)),counts_mod4=stats,example=example)


if __name__=='__main__':
    assert __debug__
    src=Path(__file__).with_name('cycle860.json')
    tables = [t for case in json.loads(src.read_text('utf8'))['cases']
              if case['twist'] for t in case['tables']]
    assert len(tables)==11
    results=[]
    for table in tables:
        row=sample(table)
        results.append(row)
        print(row,flush=True)
    data=dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
              inputs=sha256(src.read_bytes()).hexdigest(),blocks=blocks,tables=results)
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
