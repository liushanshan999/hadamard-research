"""Linear actions on F2^2 x C5 x C43 for the width-12 core."""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import permutations, product
from pathlib import Path
import json

from border860 import corr, profile, profiles, rows
from joint860 import free_rows
from index28 import groups, minimum, options, hit_bit, candidates


def signature(a, b, c, d):
    # The full sum over the five displacements is fixed for each q.
    return tuple(corr((a, b, c, d), q, h, 'V4') for q in range(4) for h in (0, 1))


def pairmatch(tables, totals, parity):
    goal = (2936, -516) + (172, 172)*3
    allowed = (1720 - sum(totals)//2 - 859) % 4
    assert allowed in (0, 2)
    checks = hits = lifts = 0
    for costs in product(*tables):
        if sum(costs) != 2936:
            continue
        checks += 1
        a,b,c,d = sorted((t[w] for t,w in zip(tables,costs)), key=len)
        # Every half sum and the target difference fit in a signed digit.
        def code(x):
            return sum(s << (16*i) for i,s in enumerate(x))
        a,b,c,d = [{code(v):s for v,s in z.items()} for z in (a,b,c,d)]
        left = defaultdict(int)
        for x,y in product(a,d):
            left[x+y] |= combine(a[x],d[y])
        g = code(goal)
        found = valid = False
        for x,y in product(b,c):
            u = left.get(g-x-y,0)
            if u:
                found = True
                if not parity or combine(u,combine(b[x],c[y])) & (1 << (allowed//2)):
                    valid = True
                    break
        hits += found
        lifts += valid
    return checks, hits, lifts


def combine(a,b):
    return 3 if 3 in (a,b) else 1 if a == b else 2


@cache
def vectors(n, kind, limit):
    result = defaultdict(dict)
    if kind == 'joint7':
        s,t,_,_ = profile(n)
        triples = [(56*i+5,a) for i,a in rows(s)], [
            (56*i+5,b) for i,b,_ in free_rows(t)], [(56*i+5,c) for i,c in rows(t)]
    else:
        triples = options(n,kind)[:3]
    for (i,a),(j,b),(k,c) in product(*triples):
        if kind in ('joint7','joint6'):
            last = [(j,b[:1]+b[:0:-1])]
        elif kind == 'twist':
            last = [(j,tuple(b[2*h%5] for h in range(5)))]
        elif kind == 'both':
            last = [(j,b)]
        else:
            last = options(n,kind)[3]
        for l,d in last:
            w = i+j+k+l
            if w > limit:
                break
            sig = signature(a,b,c,d)
            assert sig[0] == w and max(map(abs,sig)) <= 2936
            bit = hit_bit((a,b,c,d)) if kind == 'twist' else 0
            result[w][sig] = result[w].get(sig,0) | (1 << bit)
    return result


def test(kind):
    results = []
    for totals in profiles():
        if kind == 'joint7':
            if any(s%14 == 7 for n in totals for s in profile(n)):
                continue
            mins = [20 + 56*sum(rows(s)[0][0] if j%2 == 0 else free_rows(s)[0][0]
                                for j,s in enumerate(profile(n))) for n in totals]
        else:
            mins = [minimum(n,kind) for n in totals]
        spare = 2936-sum(mins)
        if spare < 0:
            continue
        tabs = [vectors(n,kind,m+spare) for m,n in zip(mins,totals)]
        checks,hits,lifts = pairmatch(tabs,totals,kind == 'twist')
        results.append(dict(totals=totals,checks=checks,hits=hits,lifts=lifts))
    vectors.cache_clear()
    print(kind, [sum(r[x] for r in results) for x in ('checks','hits','lifts')],flush=True)
    return results


@cache
def cycles(n, twist):
    s,t,_,_ = profile(n)
    if twist:
        aa = candidates(s,'fixed')
        bb = [(a*a+4*b*b,(a,b,b,b,b)) for b in range(-43,44,2)
              for a in [t-4*b] if abs(a)<=43]
    else:
        aa = candidates(s,'even6')
        bb = [(a*a+2*b*b+2*c*c,(a,b,c,c,b)) for b,c in product(range(-23,24,2),repeat=2)
              for a in [t-2*b-2*c] if abs(a)<=43]
    data = defaultdict(set)
    for (i,a),(j,b) in product(aa,bb):
        if i+3*j>2936:
            continue
        # Nonzero Walsh frequencies give a-b; the remaining one gives a+3b.
        xy = []
        for k,lim in [(3,3452),(-1,2764)]:
            x = tuple(u+k*v for u,v in zip(a,b))
            e = sum(z*z for z in x)
            d = sum(x[h]*(x[(h+1)%5]-x[(h+2)%5]) for h in range(5))
            gap = 4*3452-5*e+sum(x)**2
            if e>lim or gap < 0 or gap**2 < 20*d*d:
                break
            xy.extend((e,d))
        else:
            # At y=z=0, the slice A is determined mod 3 and B by its parity of
            # negatives (paired z's away from zero). The same holds for A.
            u,v = (43-a[0])//2%2,(43-b[0])//2%2
            assert (1-2*u-a[0])%3==0
            code = ((u*v+v)%2, (u+v)%2)
            data[tuple(xy)].add(code)
    return data


def cycle_match(ns,twist):
    a,b,c,d = sorted((cycles(n,twist) for n in ns),key=len)
    def key(x,y):
        return tuple(v+w for v,w in zip(x,y))
    def enc(x):
        return x[0]*2+x[1]
    left = defaultdict(set)
    for x,y in product(a,d):
        left[key(x,y)].update(enc(p)^enc(q) for p,q in product(a[x],d[y]))
    target = (3452,0,2764,0)
    residue = (1720-sum(ns)//2-859)%4 + 1
    hits = lifts = 0
    for x,y in product(b,c):
        data = left.get(tuple(t-v-w for t,v,w in zip(target,x,y)))
        if data:
            hits += 1
            lifts += any(residue^enc(p)^enc(q) in data for p,q in product(b[x],c[y]))
    return dict(totals=ns, hits=hits, lifts=lifts)


def group_catalog():
    # Aut(F2^2) acts as the full S3 on the three nonzero points.
    elems = list(product(permutations(range(3)),range(4),range(42)))
    idx = {x:i for i,x in enumerate(elems)}
    assert len(elems)==1008
    table = [[idx[tuple(p[t] for t in r),(j+k)%4,(v+w)%42]
              for r,k,w in elems] for p,j,v in elems]
    # Groups avoiding a pure action of S3 inject into C4 x C42.
    # Enumerate all such groups as commuting lifts.
    subgroups = [frozenset([0])]
    seen = set(subgroups)
    for h in subgroups:
        if len(h)>7:
            continue
        old = {x%168 for x in h}
        for u,row in enumerate(table):
            if u%168 in old or any(row[x]!=table[x][u] for x in h):
                continue
            if u != min(row[x] for x in h):
                continue
            v,s = u,set(h)
            while v%168 not in old:
                s.update(table[v][x] for x in h)
                v = row[v]
            if v in h and frozenset(s) not in seen:
                s = frozenset(s)
                seen.add(s)
                subgroups.append(s)
    catalog = {frozenset(x['subgroup']):x['case'] for x in groups()}
    counts = Counter()
    for h in subgroups:
        if len(h)<=7 or len(h) not in [8,12,14,21]:
            continue
        pp = frozenset((int(x>=168),x//42%4,x%42//21)
                       for x in h if x%21 == 0)
        if len(h)==21:
            tag = 'cycle21' if any(x>=168 for x in h) else 'pure21'
        elif len(h)==14:
            tag = {(0,0,1):'pure14',(0,2,0):'even5',(0,2,1):'even5',
                   (1,0,1):'fixed14',(1,2,0):'joint7',(1,2,1):'joint7'}[
                       next(x for x in pp if x != (0,0,0))]
        elif len(h)==12 and any(x>=168 and table[x][table[x][x]]==0 for x in h):
            # A 3-cycle commutes with no transposition.
            assert all(x<168 for x in h if x%21==0)
            tag = 'cycle12'
        else:
            tag = catalog[pp]
        counts[tag] += 1
    minimal = [s for s in seen if len(s) in (8,12,14,21)]
    assert all(any(t<=s for t in minimal) for s in seen if len(s)>7)
    return dict(small=dict(sorted(Counter(len(s) for s in seen if len(s)<=7).items())),
                covering=dict(sorted(counts.items())))


def solve():
    assert __debug__
    groups_data = group_catalog()
    print(groups_data,flush=True)
    fixed = [abs(sum(v)) for v in product((-43,-41,-1,1,41,43),repeat=5)
             if sum(x*x for x in v)<=2936 and abs(sum(v))<=17]
    assert max(fixed)==5 and 4*26**2<3452
    cycles12 = {str(twist):[cycle_match(ns,twist) for ns in profiles()]
                for twist in (False,True)}
    for k,data in cycles12.items():
        print(k,[(r['totals'],r['hits'],r['lifts']) for r in data if r['hits']],flush=True)
    tests = {kind:test(kind) for kind in ('joint7','pure6','joint6','uniform','twist','both')}
    sources = {f:sha256(Path(__file__).with_name(f).read_bytes()).hexdigest()
               for f in ('klein860.py','index28.py','border860.py','joint860.py')}
    return dict(sources=sources,groups=groups_data,cycle_fixed_max=max(fixed),
                cycles12=cycles12,tests=tests)


if __name__=='__main__':
    result = solve()
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
