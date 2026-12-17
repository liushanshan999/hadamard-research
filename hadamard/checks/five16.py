"""A fixed-point-free order-five action on sixteen points in a bordered core."""
from hashlib import sha256
from itertools import combinations_with_replacement, product
from collections import Counter, defaultdict
from math import isqrt
from pathlib import Path
import json


def vectors(q, total):
    a = isqrt(q//4)
    span = range(-a+(1-a)%2, a+1, 2)
    return [v for v in product(span, repeat=4)
            if sum(v[:3]) == total and sum(i*i for i in v) == q//4]


def bounds():
    ts = [v for v in vectors(848,3) if v[0] <= v[1] <= v[2] and v[3] > 0]
    assert ts == [(-9,1,11,3),(-7,1,9,9)]
    results = []
    for q in range(16,433,16):
        if 864%q:
            continue
        m = (864-q)//16
        if m%2 == 0:
            results.append(dict(q=q,m=m,even=True))
            continue
        xs = vectors(q,-1)
        used = set(xs)
        triples = []
        for t in ts:
            for a,b in combinations_with_replacement(xs,2):
                c = tuple(-i-j-k for i,j,k in zip(t,a,b))
                if c>=b and c in used:
                    triples.append((t,a,b,c))
        results.append(dict(q=q,m=m,even=False,count=len(xs),triples=triples))
    assert [r['q'] for r in results if r.get('triples')] == [432]
    assert len(results[-1]['triples'])==1
    return ts,results


def orbit_table():
    # Companion action for X^4+X^3+X^2+X+1.
    def step(v):
        return (2*v) ^ (31 if v>=8 else 0)
    todo = set(range(1,16))
    orbits = []
    while todo:
        x = min(todo)
        block = []
        for _ in range(5):
            block.append(x)
            todo.remove(x)
            x = step(x)
        assert x==block[0]
        orbits.append(block)
    characters = {}
    for s in range(1,16):
        row = tuple(sum((-1)**((s&x).bit_count()) for x in block) for block in orbits)
        assert sorted(row)==[-3,1,1]
        characters.setdefault(row.index(-3),[]).append(s)
    assert [len(characters[j]) for j in range(3)]==[5,5,5]
    tested=0
    for t in product((-1,1),repeat=4):
        f = [t[0]]*16
        for v,block in zip(t[1:],orbits):
            for x in block:
                f[x]=v
        if abs(sum(f))>=14:
            continue
        sign = 1 if sum(f)>0 else -1
        label = list(t[1:]).index(-sign)
        c = sign if abs(sum(f))==6 else 0
        for j,group in [(None,[0]),*characters.items()]:
            for s in group:
                val = sum(v*(-1)**((s&x).bit_count()) for x,v in enumerate(f))
                want = 2*sign*(1 if j is None or j==label else -1)+c
                assert val==2*want
                tested+=1
    return dict(orbits=orbits,characters=characters,tested=tested)


def triple_options(t, j):
    a = range(-9,10,2)
    cross = 4 if j==0 else 0
    target = 4*27+8*cross
    assert sum(i*i for i in t)==4*27+26*cross
    assert target+2*(9*cross)==sum(i*i for i in t)
    c = 3 if j==0 else -1
    blocks = [[(x,y,z,x*x+y*y+z*z) for x,y,z in product(a,repeat=3)
               if x+y+z==u and x*x+y*y+z*z<=target-9] for u in t]
    tails = defaultdict(list)
    for z,w in product(*blocks[2:]):
        tails[z[0],z[3]+w[3]].append((z,w))
    for x,y in product(*blocks[:2]):
        for z,w in tails[c-x[0]-y[0],target-x[3]-y[3]]:
            yield x[:3]+y[:3]+z[:3]+w[:3]


def small_quotient(ts):
    opts = [list(triple_options(t,j)) for j,t in enumerate(ts)]
    print('ternary lists',list(map(len,opts)), flush=True)
    def encode(v):
        return sum(x << (7*i) for i,x in enumerate(v))
    sizes = [len(v) for v in opts]
    keys = [defaultdict(list) for _ in opts]
    for j,row in enumerate(opts):
        for i,v in enumerate(row):
            keys[j][v[0],v[1]].append((encode(v),i))
    def pairs(j, a, b):
        for (u,v),start in keys[j].items():
            end = keys[j+1].get((a-u,b-v),())
            if end:
                for (x,k),(y,l) in product(start,end):
                    yield x+y,k,l
    hits = 0
    checked = [0,0]
    witness = None
    for a,b0 in product(range(-18,20,2),repeat=2):
        index = Counter()
        sample = {}
        for key,i,j in pairs(0,a,b0):
            index[key]+=1
            checked[0]+=1
            if witness is None:
                sample[key]=(i,j)
        for key,k,l in pairs(2,-a,-b0):
            checked[1]+=1
            hits+=index[-key]
            if witness is None and -key in sample:
                i,j=sample[-key]
                v = [opts[0][i],opts[1][j],opts[2][k],opts[3][l]]
                assert not any(map(sum,zip(*v)))
                b = [[(x+y)//2 for x,y in zip(v[0],u)] for u in v[1:]]
                assert max(sum(map(abs,col)) for col in zip(*b))<=9
                witness=v
    assert checked==[sizes[0]*sizes[1],sizes[2]*sizes[3]] and hits==409027088
    return dict(sizes=sizes,pairs=checked,hits=hits,example=witness)


def solve():
    assert __debug__
    ts,table = bounds()
    ternary = small_quotient(table[-1]['triples'][0])
    print(ternary,flush=True)
    return dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
                action=orbit_table(),totals=ts,table=table,ternary=ternary)


if __name__=='__main__':
    result = solve()
    print(result['table'])
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
