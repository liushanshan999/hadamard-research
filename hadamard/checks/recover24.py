"""Reconstruct every surviving projection and test the C13 origin modulo 48."""
from functools import cache
from hashlib import sha256
from itertools import product
from math import comb, prod
from pathlib import Path
import json
import subprocess
import sys
import numpy as np


root = Path(__file__).resolve().parent
shifts = [(k, t) for k in range(4) for t in range(1, 6)]
target = np.array([(3192-(-260 if not k else 52))//4 % 12 for k, _ in shifts])


@cache
def choices(s):
    out = []
    for v in product((-1, 1), repeat=6):
        if v[0]+2*sum(v[1:]) == s:
            out.append(v+v[:0:-1])
    assert len(out) == comb(5, (11-s)//4)
    return out


@cache
def vectors(s):
    w = np.array(list(product(*(choices(v) for v in s))), dtype=np.int16)
    w = w[:, [0, 1, 2, 3, 2, 1], :]
    sums = np.stack([(w*np.roll(w, (k, t), axis=(1, 2))).sum(axis=(1, 2))
                     for k, t in shifts], axis=1)
    assert not ((66-sums) % 4).any()
    return np.unique((66-sums)//4 % 12, axis=0).astype(np.int8)


def keys(a, b, right):
    # Equality of all 20 entries forces equality of this 16-entry subvector.
    use = [i for i in range(20) if i % 5 != 4]
    powers = np.array([12**i for i in range(16)], dtype=np.int64)
    for i in range(0, len(a), 128):
        values = a[i:i+128, None, use]+b[None, :, use]
        if right:
            values = target[use].astype(np.int8)-values
        yield ((values % 12) @ powers).ravel()


def check(s):
    vs = sorted((vectors(w) for w in s), key=len)
    a, b, c, d = vs
    if len(a)*len(d) > len(b)*len(c):
        a, b, c, d = b, a, d, c
    left = np.unique(np.concatenate(list(keys(a, d, False))))
    hits = 0
    for v in keys(b, c, True):
        found = np.searchsorted(left, v)
        hits += int(np.sum(left[found % len(left)] == v))
    return dict(origin=s, choices=[prod(len(choices(i)) for i in w) for w in s],
                signatures=list(map(len, vs)), left_keys=len(left), matches=hits)


def recover(exe):
    assert __debug__
    data = json.loads((root/'quarter143.json').read_text())
    assert all(sha256((root/name).read_bytes()).hexdigest() == h
               for name, h in data['sources'].items())
    cases = [w for w in data['cases'] if w['parity']]
    text = ''.join(' '.join(map(str, r[:4]))+'\n' for w in cases for r in w['order'])
    lines = iter(subprocess.check_output([exe], input=text, encoding='utf8').splitlines())
    survivors = []
    origins = set()
    for case in cases:
        seen = set()
        for line in iter(lambda: next(lines), 'end'):
            nums = tuple(map(int, line.split()))
            assert len(nums) == 48 and nums not in seen
            seen.add(nums)
            blocks = np.array(nums).reshape(4, 4, 3)
            assert (blocks @ [1, 6, 6]).tolist() == [r[:4] for r in case['order']]
            e = [tuple(map(int, row)) for row in blocks[:, :, 0]]
            key = tuple(sorted(min(v, v[::-1]) for v in e))
            origins.add(key)
            survivors.append(dict(index=case['index'], projection=blocks.tolist(), origin=key))
        assert len(seen) == case['parity']
    assert next(lines, None) is None and len(survivors) == data['totals']['parity']
    print(len(survivors), len(origins), flush=True)
    tests = []
    for s in sorted(origins):
        res = check(s)
        tests.append(res)
        print(res, flush=True)
    sources = {name: sha256((root/name).read_bytes()).hexdigest()
               for name in ('recover24.cpp', 'recover24.py', 'quarter143.json')}
    return dict(sources=sources, projections=survivors, checks=tests)


if __name__ == '__main__':
    result = recover(sys.argv[1])
    Path(__file__).with_suffix('.json').write_text(json.dumps(result, indent=2)+'\n', encoding='utf8')
