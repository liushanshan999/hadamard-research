"""Binary derivatives of path defects; all arithmetic is exact."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from random import Random
import json

from path_colours import paths, analyse


def bit(i):
    return 1 << i


def rank(rows):
    basis = {}
    for w in rows:
        while w:
            i = w.bit_length()
            if i not in basis:
                basis[i] = w
                break
            w ^= basis[i]
    return len(basis)


def transpose(rows):
    n = len(rows)
    return [sum((w >> j & 1) << i for i,w in enumerate(rows)) for j in range(n)]


def mv(rows, x):
    return sum(((x & w).bit_count() & 1) << i for i,w in enumerate(rows))


def fold(p,x):
    return min(x % p, -x % p)-1


def matrix(p, a):
    r = p//2
    mask = bit(r)-1
    b = mask ^ a
    rows = []
    for i in range(1,r+1):
        w = (bit(fold(p,i*((p+1)//2)))) ^ (a & bit(i-1))
        for j in range(1,r+1):
            u,v = fold(p,i-j), fold(p,i+j)
            if ((u>=0 and b>>u&1) ^ (v>=0 and b>>v&1)):
                w ^= bit(j-1)
        rows.append(w)
    return rows


def polars(a, lines):
    n = len(lines)
    allowed = [[(i,j) for i,j in line if not ((a>>i ^ a>>j)&1)] for line in lines]
    deriv = []
    for line in allowed:
        w = 0
        for i,j in line:
            w ^= bit(i) ^ bit(j)
        deriv.append(w)
    forms = []
    for t,line in enumerate(allowed):
        # Polar of binomial(d,2)+b: outer product, edge diagonals and cut terms.
        l = deriv[t]
        rows = [l if (l>>i)&1 else 0 for i in range(n)]
        for i,j in line:
            u = bit(i) ^ bit(j)
            v = deriv[i] ^ deriv[j]
            rows[i] ^= u ^ v
            rows[j] ^= u ^ v
            while v:
                k = v & -v
                rows[k.bit_length()-1] ^= u
                v ^= k
        forms.append(rows)
    return deriv,forms


def check(p,a,lines,rng):
    n = p//2
    mask = bit(n)-1
    d,q = polars(a,lines)
    assert d == matrix(p,a)
    dt = transpose(d)
    h = [bit(fold(p,2*i)) ^ bit(fold(p,((p+1)//2)*i)) for i in range(1,n+1)]
    assert [x^y for x,y in zip(d,dt)] == h
    assert mv(d,a)==mv(d,mask)==mv(dt,mask)==0
    total = [0]*n
    for form in q:
        assert all(w>>i&1==0 for i,w in enumerate(form))
        for i,w in enumerate(form):
            total[i] ^= w
    assert total == [mv(dt,w) for w in dt]
    assert rank(d)*2 >= rank(h)
    assert rank(total) >= 2*rank(d)-n+(n%2)
    def value(x):
        c = [(a>>i&1)+2*(x>>i&1) for i in range(n)]
        neg,z = analyse(c,lines)
        sums = [sum(1-2*v for v,k in zip(neg,c) if k==j) for j in range(4)]
        assert 2*sum(z)==sum(v*v for v in sums)-sum(neg)
        return sum(v<<i for i,v in enumerate(neg)), sum((v%2)<<i for i,v in enumerate(z))
    for _ in range(2 if n>24 else 4):
        x,y = rng.getrandbits(n),rng.getrandbits(n)
        (e0,q0),(ex,qx),(ey,qy),(ez,qz) = map(value,[0,x,y,x^y])
        assert ex^e0 == mv(d,x) and ey^e0 == mv(d,y) and e0^ex^ey^ez==0
        assert q0^qx^qy^qz == sum(((mv(f,x)&y).bit_count()%2)<<j for j,f in enumerate(q))
    span = rank(sum(w << (i*n) for i,w in enumerate(f)) for f in q)
    return dict(weight=a.bit_count(),linear=rank(d),total=rank(total),span=span,
                common_kernel=n-rank(w for f in q for w in f),
                min_rank=min(map(rank,q)),max_rank=max(map(rank,q)))


def degrees(p):
    rng = Random(p)
    n = p//2
    lines = paths(p)
    stats = Counter()
    for a in [0,1]+[rng.getrandbits(n) for _ in range(6)]:
        values = []
        for x in range(bit(n-1)):
            _,z = analyse([(a>>i&1)+2*(x>>i&1) for i in range(n)],lines)
            values.append(sum((v%8) << (3*i) for i,v in enumerate(z)))
        for i in range(n-1):
            for x in range(bit(n-1)):
                if x>>i&1:
                    values[x] ^= values[x^bit(i)]
        ds = tuple(max((x.bit_count() for x,w in enumerate(values)
                        if w & (j*sum(8**i for i in range(n)))),default=0) for j in (1,2,4))
        assert all(x<=y for x,y in zip(ds,(2,4,8)))
        stats[ds]+=1
    return dict(p=p,degree_counts=sorted(stats.items()))


def run(p):
    n = p//2
    lines = paths(p)
    rng = Random(p+100)
    samples = list(range(bit(n-1))) if n<=11 else [0,1,3]+[rng.getrandbits(n) for _ in range(4)]
    if n<=11:
        stats = Counter(tuple(check(p,a,lines,rng).values()) for a in samples)
        ans = dict(p=p,count=len(samples),fields=list(check(p,0,lines,rng)),hist=sorted(stats.items()))
        print(p,ans['count'],len(stats),flush=True)
    else:
        results = []
        for a in samples:
            row = check(p,a,lines,rng)
            print(p,row,flush=True)
            results.append(dict(a=hex(a),**row))
        ans = dict(p=p,samples=results)
    return ans


if __name__=='__main__':
    assert __debug__
    data = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
                path_source=sha256(Path(__file__).with_name('path_colours.py').read_bytes()).hexdigest(),
                degrees=[degrees(p) for p in (11,13,17,19,23)],
                tests=[run(p) for p in (7,11,13,17,19,23,47,863)])
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
