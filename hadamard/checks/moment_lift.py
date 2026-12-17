"""Exact weighted discriminants and a full reduced-moment search at p=23."""
from math import comb, isqrt, prod
from pathlib import Path
from hashlib import sha256
import json
import numpy as np


def triangle(x, y, z, p):
    return abs(x+y)-p <= z <= p-abs(x-y)


def feasible(p, residues):
    trail = []

    def visit(k):
        if k > len(residues):
            return True
        z = residues[k-1]
        for value in ((z, z-p) if z else (0,)):
            if all(triangle(trail[i-1], trail[k-i-1], value, p) for i in range(1, k//2+1)):
                trail.append(value)
                if visit(k+1):
                    return True
                trail.pop()
        return False
    return visit(1)


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def bound(p, a):
    r = p//2
    assert prime(p) and prime(r) and a >= 1
    s = r+a-1
    num = prod(i**i * (i+a-1)**(i+a-1) for i in range(1, r+1))
    den = s**(r*s)
    step = p**s
    b = 0
    while num*step < den:
        num *= step
        b += 1
    assert num < den <= num*step
    return dict(p=p, weight=a, s=s, r=r, degree=2*b, conditions=r-b,
                lhs_bits=num.bit_length(), rhs_bits=den.bit_length())


def corr(row):
    p = len(row)
    return [sum(row[i]*row[(i+j) % p] for i in range(p)) for j in range(p)]


def via_block_moments(row, k):
    p = len(row)
    v = [sum(x*pow(i, e, p) for i, x in enumerate(row)) % p for e in range(k+1)]
    return [sum((-1)**i*(comb(e, i) % p)*v[i]*v[e-i] for i in range(e+1)) % p
            for e in range(0, k+1, 2)]


def test23():
    p = 23
    r = p//2
    count = bound(p, 4)['conditions']
    assert count == 10
    # All reflection-symmetric sign words, fixing the sign at 0.
    words = np.ones((1 << r, p), dtype=np.int64)
    for j in range(1, r+1):
        words[:, j] = words[:, -j] = 1-2*((np.arange(1 << r) >> (j-1)) & 1)
    ac = np.stack([(words*np.roll(words, j, axis=1)).sum(axis=1)
                   for j in range(p)], axis=1)
    powers = np.array([[pow(j, 2*i, p) for i in range(count)] for j in range(p)],
                      dtype=np.int64)
    sig = (ac @ powers) % p
    for idx in (0, 1, 37, 238, 997, 2047):
        row = words[idx].tolist()
        assert ac[idx].tolist() == corr(row)
        assert sig[idx].tolist() == via_block_moments(row, 2*(count-1))
    left, right = np.triu_indices(len(words))
    assert p**count < 2**63
    key = np.zeros(len(left), dtype=np.int64)
    opposite = np.zeros_like(key)
    for i in range(count):
        digit = sig[left, i]+sig[right, i]
        key = key*p+digit % p
        opposite = opposite*p+(-digit) % p
    perm = np.argsort(key)
    sorted_key = key[perm]
    lo = np.searchsorted(sorted_key, opposite, side='left')
    hi = np.searchsorted(sorted_key, opposite, side='right')
    hits = set()
    constants = 0
    for u in np.flatnonzero(lo < hi):
        for w in perm[lo[u]:hi[u]]:
            if right[u] > left[w]:
                continue
            indices = (int(left[u]), int(right[u]), int(left[w]), int(right[w]))
            if indices[-1] == 0:
                constants += 1
                continue
            assert tuple(ac[list(indices)].sum(axis=0)) == (4*p,)+(0,)*(p-1)
            hits.add(indices)
    assert hits and constants == 1
    # Independent matching against the exact first eleven autocorrelations.
    # Each pair has entries 2p - 4j. The matching digit is p-j.
    key.fill(0)
    opposite.fill(0)
    for j in range(1, r+1):
        digit = (2*p-ac[left, j]-ac[right, j])//4
        assert np.all((0 <= digit) & (digit < p))
        key = key*(p+1)+digit
        opposite = opposite*(p+1)+p-digit
    assert (p+1)**r < 2**63
    perm = np.argsort(key)
    sorted_key = key[perm]
    lo = np.searchsorted(sorted_key, opposite, side='left')
    hi = np.searchsorted(sorted_key, opposite, side='right')
    exact = {(int(left[u]), int(right[u]), int(left[w]), int(right[w]))
             for u in np.flatnonzero(lo < hi) for w in perm[lo[u]:hi[u]] if right[u] <= left[w]}
    assert exact == hits
    witness = words[list(min(hits))].tolist()
    assert all(sum(x) == 0 for x in list(zip(*(corr(row) for row in witness)))[1:])
    return dict(unordered_inputs=comb(len(words)+3, 4), unordered_pairs=len(left),
                nonconstant_hits=len(hits), exact_hits=len(exact), constant_inputs=constants,
                identical=True, witness=witness)


def solve():
    assert __debug__
    cases = [bound(p, a) for p, a in [(23, 4), (47, 8), (59, 10), (83, 14),
                                        (107, 18), (167, 28), (863, 143)]]
    assert (cases[-1]['degree'], cases[-1]['conditions']) == (68, 397)
    # Separate direct checks of the quadratic case on the two square classes.
    assert all(not feasible(863, [a*(k*h)**2 % 863 for k in (1, 2, 3)])
               for a, h in ((1, 19), (-1, 21)))
    return dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
                bounds=cases, symmetric23=test23())


if __name__ == '__main__':
    result = solve()
    print(result['bounds'], result['symmetric23'])
    Path(__file__).with_suffix('.json').write_text(json.dumps(result, indent=2)+'\n', encoding='utf8')
