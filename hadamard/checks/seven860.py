"""Modulo-seven constraints on the unreflected C43 multiplier of order seven."""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import product
from math import comb, prod
from pathlib import Path
import json

from border860 import profile, profiles
from joint860 import vector


goal = (2936, -516, 172, 172, 172, 172, 172, 172)


def centered(s):
    return (s + 7) % 14 - 7


@cache
def rows(s):
    return [v for v in product((-1, 1), repeat=5) if sum(v) == centered(s)]


def involute(word):
    return tuple(word[-i][:1] + word[-i][:0:-1] for i in range(4))


def translate(word, u):
    return tuple(v[u:]+v[:u] for v in word)


@cache
def signatures(n):
    result = defaultdict(list)
    for w in product(*(rows(s) for s in profile(n))):
        if any(w > translate(v, u) for v in (w, involute(w)) for u in range(5)):
            continue
        key = tuple(x % 7 for x in vector(*w)[1:])
        result[key].append(w)
    return result


def matching_keys(ns):
    index = sorted(range(4), key=lambda i: len(signatures(ns[i])))
    a, b, c, d = (signatures(ns[i]) for i in index)
    left = defaultdict(list)
    for v, w in product(a, d):
        left[tuple((x+y) % 7 for x, y in zip(v, w))].append((v,w))
    for v, w in product(b, c):
        key = tuple((t-x-y) % 7 for t, x, y in zip(goal[1:], v, w))
        for u, z in left.get(key, []):
            keys = tuple(k for _, k in sorted(zip(index, (u, v, w, z))))
            if all(ns[i-1] != ns[i] or keys[i-1] <= keys[i] for i in range(1, 4)):
                yield keys


def collect(ns):
    count = hits = 0
    for keys in matching_keys(ns):
        # Within each repeated (sum, signature) class select an unordered
        # multiset of words. No table of the actual four-word products is needed.
        mult = Counter(zip(ns, keys))
        hits += prod(comb(len(signatures(n)[k])+c-1, c) for (n, k), c in mult.items())
        count += 1
    return dict(sums=ns, signatures=[len(signatures(n)) for n in ns],
                key_matches=count, combinations=hits)


def possible():
    return [ns for ns in profiles() if all(rows(s) for n in ns for s in profile(n))]


def solve():
    assert __debug__
    cases = [collect(ns) for ns in possible()]
    assert len(cases) == 9
    assert [(r['sums'], r['combinations']) for r in cases if r['combinations']] == [
        ((4, 6, 6, 58), 1576030)]
    sums = (4, 6, 6, 58)
    row_sums = [tuple((s-centered(s))//14 for s in profile(n)) for n in sums]
    mass = sum(map(sum, row_sums))
    energies = [(j, 102-7*j) for j in range(103) if (j-mass)%2 == 0 and abs(102-7*j) <= j]
    assert energies == [(14, 4), (16, -10)]
    sources = {f: sha256(Path(__file__).with_name(f).read_bytes()).hexdigest()
               for f in ('seven860.py', 'border860.py', 'joint860.py')}
    return dict(sources=sources, cases=cases, correction_sums=row_sums, energies=energies)


if __name__ == '__main__':
    result = solve()
    print(result['cases'], result['energies'])
    Path(__file__).with_suffix('.json').write_text(json.dumps(result, indent=2)+'\n', encoding='utf8')
