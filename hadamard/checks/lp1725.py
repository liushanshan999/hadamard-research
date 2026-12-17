"""Necessary projection tests for abelian Legendre pairs of length 1725."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
from pathlib import Path
import json


def norm(v):
    return sum(a*a for a in v)


def square_total(length, quotient):
    return 2*(length+1)-2*(length//quotient)


def third_profiles():
    goal = square_total(1725,3)
    rows = [t for t in combinations_with_replacement(range(-47,48,2),3)
            if sum(t)==1 and norm(t)<goal]
    return [(a,b) for a,b in combinations_with_replacement(rows,2) if norm(a)+norm(b)==goal]


def fifth_profiles():
    goal = square_total(1725,5)
    rows = []
    for b,c in product(range(-37,38,2), repeat=2):
        a = 1-2*b-2*c
        s = (a,b,c,c,b)
        if norm(s)<goal:
            rows.append(s)
    return [(s,t) for s,t in combinations_with_replacement(rows,2)
            if norm(s)+norm(t)==goal
            and sum(v[i]*v[(i+1)%5] for v in (s,t) for i in range(5))==-690]


@cache
def totals(n,d):
    # n sites are in d-cycles, plus at most one fixed site.
    assert n%d<=1
    return sorted({d*(n//d-2*i)+s for i in range(n//d+1)
                   for s in ([-1,1] if n%d else [0])})


@cache
def cells(s,d):
    data = set()
    for a,b in product(range(6),range(3)):
        if a%d+b%d>1:
            continue
        ordinary = 25-a-b
        for t,r in product(totals(a,d),totals(b,d)):
            u = s-23*(t+r)
            if u+2*t not in totals(ordinary,d):
                continue
            for c in totals(ordinary,d):
                if u*u+23*c*c<=3452:
                    data.add((a,b,u,c))
    return data


@cache
def channel(row,d):
    out = Counter()
    for triple in product(*(cells(s,d) for s in row)):
        a,b,u,c=zip(*triple)
        w=norm(u)+23*norm(c)
        w0=sum(u)**2+23*sum(c)**2
        if sum(a)>5 or sum(b)>2 or max(w,w0)>3452:
            continue
        cross=sum(u[i]*(c[(i+1)%3]-c[(i+2)%3]) for i in range(3))
        out[sum(a),sum(b),w,w0,abs(cross)]+=1
    return out


def extra_symmetry(profiles,d):
    stage = [0,0,0,0]
    for s,t in profiles:
        left,right=channel(s,d),channel(t,d)
        for (a,b,w,w0,h),cnt in left.items():
            for (aa,bb,z,z0,k),other in right.items():
                if a+aa!=5 or b+bb!=2:
                    continue
                stage[0]+=cnt*other
                if w+z!=3452:
                    continue
                stage[1]+=cnt*other
                if w0+z0!=3452:
                    continue
                stage[2]+=cnt*other
                if h==k:
                    stage[3]+=cnt*other
    return dict(orbit_size=d,counts=stage)


def order11():
    # S=e+22b on 150 sites. For h != 0 the requirement is
    # e.e(h) + 22 cross(h) + 484 b.b(h) = -46.
    masses = [(k, c) for k in range(151) for c in range(-k, k+1, 2)
              if 150 + 44*c + 484*k == 3406]
    assert masses == [(7, -3)]
    k, c = masses[0]
    lag = []
    for y in range(-k, k+1):
        for x in range(-2*k, 2*k+1, 2):
            e = -46 - 22*x - 484*y
            if abs(e) <= 150:
                lag.append((y, x, e, e + 2*x + 4*y))
    assert {t[0] for t in lag} == {-1, 0}
    assert [t for t in lag if t[0] == -1] == [(-1, 14, 130, 154)]
    v0 = 150 + 4*c + 4*k
    upper = max(t[3] for t in lag if not t[0])
    assert 6*v0 - 8*154 + 2*upper == -8
    assert not any(i*i+j*j == k for i,j in product(range(k+1), repeat=2))
    return dict(masses=masses, lag_columns=['bb', 'cross', 'ee', 'vv'], lag=lag,
                v0=v0, double_upper=upper, second_difference_upper=-8)


def cyclic_units():
    reasons = Counter()
    for u in range(1, 1725):
        if gcd(u, 1725) != 1:
            continue
        order = next(i for i in range(1, 881) if pow(u, i, 1725) == 1)
        if order == 1:
            reasons['identity'] += 1
            continue
        p = next(p for p in (11, 5, 2) if order % p == 0)
        v = pow(u, order//p, 1725)
        assert v != 1 and pow(v, p, 1725) == 1
        if p == 11:
            assert v % 75 == 1
            assert all(len({x*pow(v, i, 23)%23 for i in range(p)}) == 11
                       for x in range(1, 23))
            label = 'two_orbits_11'
        elif p == 5:
            assert v % 345 == 1 and v % 25 != 1
            assert all((x+5) % 25 in {x*pow(v, i, 25)%25 for i in range(p)}
                       for x in range(25) if x % 5)
            label = 'shear_5'
        else:
            d = next(d for d in (3, 23, 25) if v % d == d-1)
            label = 'reflection_' + str(d)
        reasons[label] += 1
    assert sum(reasons.values()) == 880 and reasons['identity'] == 1
    assert next(i for i in range(1, 23) if pow(863, i, 23) == 1) == 11
    return reasons


def solve():
    thirds=third_profiles()
    fifths=fifth_profiles()
    assert len(thirds)==40 and max(abs(x) for a,b in thirds for x in a+b)==39
    assert not any(len(set(a))<3 and len(set(b))<3 for a,b in thirds)
    assert not any(all(z % 3 for z in a+b) for a,b in thirds)
    assert fifths==[((33,-11,-5,-5,-11),(33,-5,-11,-11,-5))]
    assert not any(863%j==0 for j in range(2,isqrt(863)+1))
    assert pow(863,4,25)==11 and pow(11,5,25)==1
    weights=[(a,b) for a,b in product(range(151),repeat=2)
             if 150+440*a+528*b==square_total(1725,75)]
    assert weights==[(5,2)]
    extra=[extra_symmetry(thirds,d) for d in [3,4]]
    assert all(case['counts'][-1]==0 for case in extra)
    return dict(thirds=thirds,symmetric_fifths=fifths,counts21_23=weights,
                stages=['counts','energy','zero frequency','cross term'],
                counts_unit='distinct projected cell data, with sorted triples',extra=extra,
                no_order11=order11(),cyclic_units=cyclic_units())


if __name__=='__main__':
    result=solve()
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
    print(result['symmetric_fifths'],result['extra'])
