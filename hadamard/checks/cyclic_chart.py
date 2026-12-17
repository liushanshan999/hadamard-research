"""Two-polynomial charts for four complementary sequences at p = 3 mod 4."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product, permutations, combinations_with_replacement
from math import isqrt
from pathlib import Path
import json


def star(a):
    return a[:1]+a[:0:-1]


def add(a,b):
    return tuple((x+y)%len(a) for x,y in zip(a,b))


def neg(a):
    return tuple(-x%len(a) for x in a)


def mul(a,b):
    p = len(a)
    return tuple(sum(a[i]*b[j-i] for i in range(p))%p for j in range(p))


def norm(a):
    return mul(a,star(a))


def inverse(a):
    p = len(a)
    assert sum(a)%p and p%4==3
    z = (1,)+(0,)*(p-1)
    for _ in range(p-1):
        z = mul(z,a)
    z = tuple(t*pow(sum(a),-1,p)%p for t in z)
    assert mul(a,z)==(1,)+(0,)*(p-1)
    return z


def chart(a,b,c,d):
    inv = inverse(add(norm(a),norm(b)))
    u = mul(inv,add(mul(star(a),c),mul(b,star(d))))
    v = mul(inv,add(mul(star(a),d),neg(mul(b,star(c)))))
    assert add(norm(u),norm(v))==(len(a)-1,)+(0,)*(len(a)-1)
    assert image(a,b,u,v)==(c,d)
    return u,v


def image(a,b,u,v):
    return add(mul(a,u),neg(mul(b,star(v)))),add(mul(a,v),mul(b,star(u)))


def compare(p):
    words = list(product((1,p-1),repeat=p))
    one = (1,)+(0,)*(p-1)
    groups = defaultdict(list)
    for u in product(range(p),repeat=p):
        groups[norm(u)].append(u)
    charts = [(u,v) for nr,us in list(groups.items()) for u in us
              for v in groups.get(neg(add(one,nr)),())]
    assert len(charts)==(p+1)*p**((3*p-3)//2)
    generated = set()
    sizes = Counter()
    signs = set(words)
    for u,v in charts:
        found = []
        for a,b in product(words,repeat=2):
            c,d = image(a,b,u,v)
            if c in signs and d in signs:
                w = a,b,c,d
                assert chart(*w)==(u,v)
                assert image(neg(star(b)),star(a),u,v)==(neg(star(d)),star(c))
                found.append(w)
        sizes[len(found)]+=1
        assert len(found) in (0,4*p,8*p)
        generated.update(found)
    def ac(w):
        x = tuple(1 if v==1 else -1 for v in w)
        return tuple(sum(x[i]*x[i-j] for i in range(p)) for j in range(1,p))
    dct = defaultdict(list)
    table = {w:ac(w) for w in words}
    for a,b in product(words,repeat=2):
        dct[tuple(x+y for x,y in zip(table[a],table[b]))].append((a,b))
    direct = {pair+other for k,l in list(dct.items()) for pair in l
              for other in dct.get(tuple(-x for x in k),())}
    assert direct==generated
    print(p,sizes,len(direct),flush=True)
    return dict(p=p,charts=len(charts),word_counts=sorted(sizes.items()),
                direct=len(direct),generated=len(generated),same_words=True)


def totals(p):
    circle = {(u,v) for u,v in product(range(p),repeat=2) if (1+u*u+v*v)%p==0}
    assert len(circle)==p+1
    cases = defaultdict(list)
    for w in combinations_with_replacement(range(1,isqrt(4*p)+1,2),4):
        if sum(x*x for x in w)!=4*p:
            continue
        for z in set(permutations(w)):
            for signs in product((1,-1),repeat=4):
                a,b,c,d = [x*y for x,y in zip(z,signs)]
                v = pow(a*a+b*b,-1,p)
                key = (v*(a*c+b*d)%p,v*(a*d-b*c)%p)
                assert key in circle and (a*key[0]-b*key[1]-c)%p==0
                assert (a*key[1]+b*key[0]-d)%p==0
                cases[key].append((a,b,c,d))
    assert set(cases)==circle and {len(x) for x in cases.values()}=={16}
    hist = Counter()
    for rows in cases.values():
        assert len(set(rows))==16
        for a in rows:
            assert sorted(sum(x*y for x,y in zip(a,b)) for b in rows)==(
                [-4*p]+[-2*p]*4+[0]*6+[2*p]*4+[4*p])
        hist[len({tuple(sorted(map(abs,w))) for w in rows})]+=1
    print(p,'projections',len(cases),hist,flush=True)
    return dict(p=p,count=len(cases),per_plane=16,types=sorted(hist.items()),
                example=dict(uv=min(cases),sums=sorted(cases[min(cases)])))


if __name__=='__main__':
    assert __debug__
    results = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
                   small=compare(3),totals=[totals(p) for p in (7,11,19,23,47,863)])
    Path(__file__).with_suffix('.json').write_text(json.dumps(results,indent=2)+'\n',encoding='utf8')
