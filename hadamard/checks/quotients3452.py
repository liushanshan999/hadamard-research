"""Exact quotient tests for order 4*863; no search over full Hadamard matrices."""
from hashlib import sha256
from itertools import combinations_with_replacement, product
from pathlib import Path
import json


def squares(t):
    return [v for v in combinations_with_replacement(range(30), 4)
            if sum(x*x for x in v) == t]


def thirteen(q):
    k = 864//q-1
    fibers = 4*q*k//27
    target = 4*q*k + 26*4
    shapes = [(a, b) for a in range(fibers+1) for b in range(fibers+1-a)
              if fibers + 624*a + 728*b == target]
    return dict(q=q, k=k, fibers=fibers, target=target, counts_25_27=shapes)


def order54():
    # Each entry records the singleton sum, half the sum of the two orbit
    # signs, and the compressed value. A simultaneous sign and a swap
    # arrange the two compressed values as u >= |v|.
    values = {a+26*b: a for a in range(-7, 8, 2) for b in (-1, 0, 1)}
    pairs = [(u, v) for u, v in product(values, repeat=2)
             if u >= abs(v) and (u-v)**2 <= 212 and (u+v)**2 <= 3452]
    tests = 0
    budgets = []
    for data in combinations_with_replacement(pairs, 4):
        tests += 1
        if sum((u-v)**2 for u, v in data) == 212 and sum((u+v)**2 for u, v in data) == 3452:
            budgets.append(sum(values[u]**2+values[v]**2 for u, v in data))
    limited = sum(values[u]**2+values[v]**2 <= 64-6 for u, v in pairs)
    assert len(pairs) == 53 and limited == 41 and budgets == [168, 168]
    return dict(pairs=len(pairs), multisets=tests, singleton_budgets=budgets,
                required=64, individually_feasible=limited, matches=budgets.count(64))


def order216():
    large = sorted({abs(a+26*b) for a, b in product((-3, 3), (-1, 0, 1))})
    shapes = [(s, a, b) for s in large for a in range(32) for b in range(32-a)
              if 31+s*s+624*a+728*b == 872+26*12]
    assert shapes == [(23, 1, 0)]
    upper = max((23+25+6)**2+3*8**2, (23+7)**2+(25+7)**2+2*8**2)
    assert upper == 3108 < 3452
    return dict(exceptional_27=large, shapes=shapes, upper=upper)


def seven():
    # Each fiber has a singleton and two orbits of size 3.
    vals = sorted({abs(a+3*b+3*c) for a, b, c in product((-1, 1), repeat=3)})
    assert vals == [1, 5, 7]
    target = 3024-6*428
    counts = [(a, b) for a in range(433) for b in range(433-a)
              if 432+24*a+48*b == target]
    assert counts == [(1, 0)]
    # In a normalized exceptional fiber the sequence sum is 5, the
    # nontrivial transform has real part -2 and imaginary part 0.
    totals = []
    for r in squares(863):
        for t in sorted(set(r)):
            for sign in (-1, 1):
                s = sign*2*t
                u2 = 3452 - s*s + (s-7)**2
                c2 = (3452-u2)//7
                if c2 >= 0 and c2 % 4 == 1:
                    totals.append(dict(half_sums=r, exceptional_sum=s, c_norm=c2))
    return dict(target=target, counts_5_7=counts, possible_totals=totals)


def pair431():
    # Split the two sign layers into disjoint ternary arrays. The one of
    # squared norm 863 has sums congruent to its central entries modulo d.
    sol = squares(863)
    test = {}
    for d in (1, 2, 5, 10, 43, 86, 215, 430):
        test[d] = [a for a in sol if all(x % d in {0, 1, d-1} for x in a)]
    assert [d for d, v in test.items() if v] == [1, 2, 5]
    assert len(test[5]) == 5
    assert all(sum(x % 5 == 0 for x in a) == 1 for a in test[5])
    return test


def check_small():
    # Check every pair of sign layers at length 3, using a fourth power of
    # their histogram rather than testing one favorable example.
    hist = {}
    for row in product((-1, 1), repeat=6):
        a, b = row[:3], row[3:]
        u = tuple((x+y)//2 for x, y in zip(a, b))
        v = tuple((x-y)//2 for x, y in zip(a, b))
        assert all(abs(x)+abs(y) == 1 for x, y in zip(u, v))
        assert tuple(x+y for x, y in zip(u, v))+tuple(x-y for x, y in zip(u, v)) == row
        sig = []
        for h in range(2):
            def r(x, y):
                return sum(x[j]*y[(j+h) % 3] for j in range(3))
            same = r(a, a)+r(b, b)
            opposite = r(a, b)+r(b, a)
            assert (same, opposite) == (2*(r(u, u)+r(v, v)), 2*(r(u, u)-r(v, v)))
            sig.extend((same, opposite))
        key = tuple(sig)
        hist[key] = hist.get(key, 0)+1
    hits = 0
    for block in product(hist, repeat=4):
        if tuple(map(sum, zip(*block))) == (24, 4, -4, 4):
            n = 1
            for sig in block:
                n *= hist[sig]
            hits += n
    assert hits > 0
    return dict(ordered_inputs=64**4, ordered_hits=hits)


def solve():
    assert __debug__
    cases = [thirteen(q) for q in range(2, 433, 2) if 864 % q == 0 and q % 27 == 0]
    assert cases[1]['q'] == 108 and not cases[1]['counts_25_27']
    assert not cases[3]['counts_25_27']
    return dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
                order13=cases, split54=order54(), split216=order216(), order3_on_seven=seven(),
                length862=pair431(), small=check_small())


if __name__ == '__main__':
    result = solve()
    print(result['order13'], result['split54'], result['split216'], result['small'])
    Path(__file__).with_suffix('.json').write_text(json.dumps(result, indent=2)+'\n', encoding='utf8')
