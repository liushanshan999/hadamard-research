"""Small integer certificates for the order-124 corner, independent of the lift."""
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import json

import numpy as np


TYPES = ((2, 3, 3, 3), (2, 1, 1, 5))
PAIRS = tuple(combinations(range(4), 2))
QUADRATIC = tuple(combinations_with_replacement(range(4), 2))


def matrix(a, b, c, d):
    return np.array([[a, b, c, d], [b, -a, d, -c],
                     [c, -d, -a, b], [d, c, -b, -a]], dtype=np.int64)


def signed_columns(w):
    return tuple(sorted(tuple(map(int, v if v[0] > 0 else -v)) for v in w.T))


def normalization(row):
    w = matrix(*row)
    keys = {signed_columns(w[list(p)] * np.array(s)[:, None])
            for p in permutations(range(4)) for s in product((-1, 1), repeat=4)}
    tested = 0
    for perm in sorted(set(permutations(row))):
        for signs in product((-1, 1), repeat=4):
            a, b, c, d = np.array(perm) * signs
            # The order of the off-diagonal signs is that of regular213.md (3).
            actual = np.array([[-a, b, c, d], [b, a, -d, c],
                               [c, d, a, -b], [d, -c, b, a]])
            assert np.array_equal(actual @ actual.T, 31 * np.eye(4, dtype=np.int64))
            assert signed_columns(actual) in keys
            tested += 1
    return tested


def check_short(data):
    pairs = [(u, v) for u in range(1, 16) for v in range(u, 16)
             if (u*u + v*v + 1) % 31 == 0]
    directions = [(1, h) for h in range(8)] + [(g, 1) for g in range(0, 8, 2)]
    todo = set(product(pairs, directions))
    for entry in data:
        u, v = entry['pair']
        g, h = entry['direction']
        todo.remove(((u, v), (g, h)))
        r, s = entry['r'], entry['s']
        assert any((r-k*g) % 8 == (s-k*h) % 8 == 0 for k in range(8))
        a, b = entry['alpha'], entry['beta']
        assert (a-u*r-v*s) % 31 == (b-v*r+u*s) % 31 == 0
        n = entry['n']
        assert n % 4 == 0 and 31*n == 4*(a*a+b*b+r*r+s*s)
        assert 0 < n < 2*max(abs(a), abs(b))
    assert not todo
    even = []
    for (u, v), r in zip(pairs, (2, 6, 4, 2), strict=True):
        a, b = (u*r + 15) % 31 - 15, (v*r + 15) % 31 - 15
        n, rem = divmod(4*(a*a+b*b+r*r), 31)
        assert rem == r % 2 == n % 4 == 0 and 0 < n < 2*max(abs(a), abs(b))
        even.append([u, v, r, a, b, n])
    return even


# The coefficients multiply (v0^2,v0*v1,...,v2*v3,v3^2), without doubling.
# The entries for the transpose follow by swapping coordinates 1 and 2.
SECOND = (
    (12, 0, -24, -8, 12, 8, -24, -8, 0, -8),
    (12, -10, 2, -26, -7, -28, -2, 15, 8, -11),
    (-8, -16, -16, 0, 16, 0, 16, 16, -16, -8),
    (16, 16, 16, 0, -8, 0, -16, -8, 16, 16),
    (-11, 8, 2, 26, 15, 28, -2, -7, -10, 12),
    (-8, 0, 24, 8, -8, -8, 24, 12, 0, 12),
)


def coefficients(row, pair, transposed):
    i, j = pair
    if row == TYPES[0]:
        k, l = ((2, 3), (3, 1), (1, 2), (0, 3), (2, 0), (0, 1))[PAIRS.index(pair)]
        if transposed:
            k, l = l, k
        c = {(i, i): 9, (j, j): 9, tuple(sorted((i, k))): -18 if i == 0 else 18,
             tuple(sorted((j, l))): -18 if i == 0 else 18}
        return [c.get(q, 0) for q in QUADRATIC]
    swap = (0, 2, 1, 3) if transposed else (0, 1, 2, 3)
    def perm(p):
        return tuple(sorted(swap[a] for a in p))
    values = SECOND[PAIRS.index(perm(pair))]
    return [values[QUADRATIC.index(perm(q))] for q in QUADRATIC]


def column_checks(row):
    w = matrix(*row)
    cols = np.array(list(product(range(-8, 9), repeat=4)), dtype=np.int64)
    checks = []
    for transposed, pair in product((False, True), PAIRS):
        mat = w.T if transposed else w
        val = cols @ mat[list(pair)].T
        use = cols[((abs(val) <= 16) & (val % 8 == 0)).all(axis=1)]
        count = (abs(use) == 8).sum(axis=1)
        coef = coefficients(row, pair, transposed)
        forms = np.stack([use[:, i] * use[:, j] for i, j in QUADRATIC], axis=1)
        assert np.all(forms @ coef >= 768*count)
        trace = sum(c for c, (i, j) in zip(coef, QUADRATIC) if i == j)
        checks.append(dict(transpose=transposed, pair=pair, admissible=len(use),
                           coefficients=coef, trace=trace, upper=trace//3))
    assert max(x['upper'] for x in checks) == (6 if row == TYPES[0] else 5)
    return checks


def check():
    record = Path(__file__).with_name('three32.json')
    data = json.loads(record.read_text(encoding='utf8'))
    for key, filename in (('source', 'three32.py'), ('dependency', 'walsh32.py')):
        assert data[key] == sha256(record.with_name(filename).read_bytes()).hexdigest()
    frame = data['frame124']
    a = np.array([[1 if t == '+' else -1 for t in row] for row in frame['signs']])
    assert all(set(row) <= {'+', '-'} for row in frame['signs'])
    assert a.shape == (124, 13) and np.array_equal(a.T @ a, 124*np.eye(13, dtype=np.int64))
    assert min(frame['relation']) > 0 and max(frame['relation']) < 31
    assert not np.any(a @ frame['relation'] % 31)
    return dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
                dependency=sha256(record.read_bytes()).hexdigest(),
                short=check_short(frame['frequencies']['certificates']),
                types=[dict(row=row, normalized=normalization(row),
                            checks=column_checks(row)) for row in TYPES])


if __name__ == '__main__':
    assert __debug__
    value = check()
    for case in value['types']:
        print(case['row'], case['normalized'], [c['upper'] for c in case['checks']])
    Path(__file__).with_suffix('.json').write_text(json.dumps(value, indent=2)+'\n',
                                                   encoding='utf8')
