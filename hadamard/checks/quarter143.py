"""Exact projection and parity checks for order 24 on C6 x C11 x C13."""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json
import subprocess
import sys

from coupled143 import patterns, table
from multiplier143 import subgroup


def classification():
    groups = []
    for rest in combinations(subgroup(4)[1:], 7):
        p = {1, *rest}
        if any(a*b % 858 not in p for a, b in product(p, repeat=2)):
            continue
        group = {a*b % 858 for a, b in product(p, subgroup(3))}
        assert len(group) == 24
        g = {(a % 6, a % 11, a % 13) for a in group}
        assert (1, 1, 12) in g
        if (1, 1, 5) in g:
            reason = 'pure12'
        elif (5, 1, 5) in g:
            reason = 'fixed_rows'
        elif (1, 10, 5) in g:
            assert (5, 1, 1) in g
            reason = 'fixed_origin'
        else:
            assert (5, 1, 1) in g and (1, 10, 1) in g
            reason = 'projection'
        groups.append(dict(case=reason, two_part=sorted(p)))
    assert Counter(g['case'] for g in groups) == dict(
        pure12=3, fixed_rows=2, fixed_origin=1, projection=1)
    return groups


def check_cost_bound():
    # Independently enumerate raw data at y=0 and on each of the five pairs.
    states = list(product((-1, 1), repeat=3))
    for fixed in states:
        for pairs in product(states, repeat=5):
            e, x, y = (v+2*sum(col) for v, col in zip(fixed, zip(*pairs)))
            assert tuple((-1)**((11-v)//2) for v in (e, x, y)) == fixed
            t = [a+6*(b+c) for a, b, c in (fixed, *pairs)]
            cost = (t[0]**2-1+2*sum(z*z-1 for z in t[1:]))//24
            low = (t[0]**2-1)//24 + 5*abs((x+y)//2-sum(fixed[1:])//2)
            assert cost >= low and (cost-low) % 4 == 0
            for v, col in zip((e, x, y), zip(*pairs)):
                assert ((11-v)//4) % 2 == col.count(-1) % 2


@cache
def channels(s):
    return [(a-(b+c)//2, (b-c)//2)
            for a, b, c in product(range(-11, 12, 2), repeat=3) if a+6*(b+c) == s]


def solve(exe):
    assert __debug__ and set(table) == set(range(-23, 24, 2))
    assert all(channels(s) for s in table)
    groups = classification()
    check_cost_bound()
    cases = list(patterns(pure=True))
    rows = sorted({r[:4] for w in cases for r in w})
    assert (len(cases), len(rows)) == (60, 52)
    commands = [r+(0,) for r in rows]
    commands.extend(tuple(rows.index(r[:4]) for r in w)+(-1,) for w in cases)
    text = ''.join(' '.join(map(str, c))+'\n' for c in commands)
    result = []
    with subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          encoding='utf8') as proc:
        proc.stdin.write(text)
        proc.stdin.close()
        n = {r: int(proc.stdout.readline()) for r in rows}
        for i, w in enumerate(cases):
            tag, *raw = proc.stdout.readline().split()
            assert tag == 'M'
            matches, costs, parity, tested = map(int, raw)
            a, b, c, d = sorted(n[r[:4]] for r in w)
            assert tested == a*d+b*c and 0 <= parity <= costs <= matches
            result.append(dict(index=i, order=w, matches=matches, costs=costs,
                               parity=parity, pairs=tested))
            print(i, matches, costs, parity, flush=True)
        assert proc.wait() == 0
    sources = {name: sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
               for name in ('quarter143.cpp', 'six143.cpp', 'coupled143.py',
                            'multiplier143.py', 'quarter143.py')}
    counts = {k: sum(r[k] for r in result) for k in ('matches', 'costs', 'parity', 'pairs')}
    print(counts)
    return dict(sources=sources, groups=groups, profiles=len(cases), rows=len(rows),
                single_arrays=sum(n.values()), totals=counts, cases=result)


if __name__ == '__main__':
    data = solve(sys.argv[1])
    Path(__file__).with_suffix('.json').write_text(json.dumps(data, indent=2)+'\n', encoding='utf8')
