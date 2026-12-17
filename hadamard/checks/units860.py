"""Enumerate actual unit subgroups modulo 860, including their odd parts."""
from collections import Counter
from math import gcd
from pathlib import Path
import json

from index28 import groups


def lattice():
    units = [u for u in range(860) if gcd(u, 860) == 1]
    assert len(units) == 336
    # From S adjoin one coset generator. In the abelian group the resulting
    # subgroup is the disjoint union S, uS, ..., up to the first return to S.
    todo = [frozenset([1])]
    seen = set(todo)
    for s in todo:
        missing = set(units) - s
        while missing:
            u = min(missing)
            # Skip only uS. Higher powers may generate a proper subgroup.
            missing.difference_update({u * x % 860 for x in s})
            v = u
            out = set(s)
            while v not in s:
                out.update(v * x % 860 for x in s)
                v = v * u % 860
            new = frozenset(out)
            if new not in seen:
                todo.append(new)
                seen.add(new)
    return sorted(seen, key=lambda s: (len(s), sorted(s)))


def two_part(s):
    return tuple(sorted((int(x % 4 == 3), [1, 2, 4, 3].index(x % 5), int(x % 43 == 42))
                        for x in s if pow(x, 4, 860) == 1))


def classify(s, catalog):
    p = two_part(s)
    if len(s) == 21:
        assert all(x % 20 == 1 for x in s)
        return 'fiber21'
    if len(s) == 14:
        assert len(p) == 2
        return {(0, 0, 1): 'fiber14', (0, 2, 0): 'even5', (0, 2, 1): 'even5',
                (1, 0, 0): 'reflection4', (1, 0, 1): 'fixed14',
                (1, 2, 0): 'joint7', (1, 2, 1): 'joint7'}[p[1]]
    assert (len(s), len(p)) in [(8, 8), (12, 4)]
    return catalog[p]


def solve():
    all_groups = lattice()
    catalog = {d['subgroup']: d['case'] for d in groups()}
    counts = Counter(map(len, all_groups))
    assert len(all_groups) == 4 * (1 + 7 + 11 + 7 + 1)
    assert [counts[n] for n in [8, 12, 14, 21]] == [7, 11, 7, 1]
    minimal = [s for s in all_groups if len(s) in (8, 12, 14, 21)]
    assert all(any(t <= s for t in minimal) for s in all_groups if len(s) > 7)
    assert {two_part(s) for s in minimal if len(s) in (8, 12)} == set(catalog)
    records = []
    for s in minimal:
        assert all(x * y % 860 in s for x in s for y in s)
        odd = [x for x in sorted(s) if pow(x, 21, 860) == 1]
        assert all(x % 20 == 1 for x in odd)
        assert len(odd) * len(two_part(s)) == len(s)
        records.append(dict(order=len(s), index=336//len(s), units=sorted(s),
                            odd=odd, two_part=two_part(s), case=classify(s, catalog)))
    return dict(counts=dict(sorted(counts.items())), total=len(all_groups),
                above_seven=sum(v for k, v in counts.items() if k > 7),
                covering_subgroups=records)


if __name__ == '__main__':
    result = solve()
    print(result['counts'], result['above_seven'], len(result['covering_subgroups']))
    Path(__file__).with_suffix('.json').write_text(json.dumps(result, indent=2)+'\n', encoding='utf8')
