"""Exact row-energy retention under Hamming masks of weight at most 61."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
import json
from math import comb, isqrt
from pathlib import Path


N, R = 863, 61
VALUES = range(1, isqrt(4*N-3)+1, 2)
BALL = [comb(4*N, w) for w in range(R+1)]
# For degree w <= R all intermediate coefficients count disjoint masks
# on at most four rows. Larger degrees cannot carry into the retained ones.
BITS = sum(BALL).bit_length()
BASE = 1 << BITS
KEEP = (1 << (BITS*(R+1))) - 1


@cache
def transitions(s):
    """Group row masks by absolute final sum, packing weight w in digit w."""
    a = (N-s)//2
    out = defaultdict(int)
    for w in range(R+1):
        total = 0
        for j in range(w+1):
            count = comb(a, j)*comb(N-a, w-j)
            t = abs(s+4*j-2*w)
            out[t] += count << (BITS*w)
            total += count
        assert total == comb(N, w)
    return {t: out[t] for t in VALUES}


PAIRS = defaultdict(list)
for x, y in product(VALUES, repeat=2):
    PAIRS[x*x+y*y].append((x, y))
ENERGIES = sorted(e for e in PAIRS if 4*N-e in PAIRS)


@cache
def pair(s, t):
    left, right = transitions(s), transitions(t)
    return {e: sum(left[a]*right[b] for a, b in PAIRS[e]) & KEEP for e in ENERGIES}


def profile(s):
    left, right = pair(*s[:2]), pair(*s[2:])
    packed = sum(left[e]*right[4*N-e] for e in ENERGIES) & KEEP
    counts = []
    for bound in BALL:
        packed, count = divmod(packed, BASE)
        assert 0 <= count <= bound
        counts.append(count)
    # A one-bit flip preserves the total exactly when a row of sum 1
    # becomes a row of sum -1. The empty mask always preserves it.
    assert not packed and counts[:2] == [1, s.count(1)*((N+1)//2)]
    return counts


def solve():
    shells = [s for s in combinations_with_replacement(VALUES, 4)
              if sum(v*v for v in s) == 4*N]
    ordered = sum(len(PAIRS[e])*len(PAIRS[4*N-e]) for e in ENERGIES)
    assert len(shells) == 42 and ordered*16 == 13824
    # Count row pairs in both directions, using that negating both rows
    # preserves their distance and exchanges the two signed target choices.
    sizes = {s: comb(N, (N-s)//2) for s in VALUES}
    for s, t in product(VALUES, repeat=2):
        assert sizes[s]*transitions(s)[t] == sizes[t]*transitions(t)[s]
    rows = {s: profile(s) for s in shells}
    maxima = {}
    for start in (0, 1, 57, 61):
        den = sum(BALL[start:])
        top = max(sum(y[start:]) for y in rows.values())
        maxima[f"{start}..{R}"] = dict(
            masks=den, retained=top, ratio=str(Fraction(top, den)),
            absolute_sums=[s for s, y in rows.items() if sum(y[start:]) == top])
    return dict(n=N, radius=R, source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                digit_bits=BITS, signed_orderings=16*ordered, masks_by_weight=BALL,
                maxima=maxima, rows=[dict(absolute_sums=s, retained_by_weight=y)
                                     for s, y in rows.items()])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    record = solve()
    for label, item in record["maxima"].items():
        print(label, item["absolute_sums"], float(Fraction(item["ratio"])))
    Path(__file__).with_suffix(".json").write_text(json.dumps(record, indent=2)+"\n", encoding="utf8")
