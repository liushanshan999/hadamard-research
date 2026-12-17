"""Finite checks for twisted quadratic phases and same-row-sum mod-eight neighbours."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
import json
from math import comb, factorial, prod
from pathlib import Path


def digest(data):
    return sha256(json.dumps(data, separators=(",", ":")).encode()).hexdigest()


def walsh(values):
    a = list(values)
    step = 1
    while step < len(a):
        for start in range(0, len(a), 2*step):
            for j in range(start, start+step):
                a[j], a[j+step] = a[j]+a[j+step], a[j]-a[j+step]
        step *= 2
    return a


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            j = x.bit_length()
            if j not in basis:
                basis[j] = x
                break
            x ^= basis[j]
    return len(basis)


def rotate(n, x, j):
    j %= n
    return ((x << j) | (x >> (n-j))) & ((1 << n)-1)


def image_codes(n):
    dims = Counter()
    for h in range(1 << n):
        generators = [rotate(n, h, j) ^ rotate(n, h, -j) for j in range(1, n//2+1)]
        assert all((x & y).bit_count() % 2 == 0 for x in generators for y in generators)
        d = rank(generators)
        shortened = d - rank(x & ~h for x in generators)
        assert 2*shortened <= h.bit_count()
        dims[h.bit_count(), d, shortened] += 1
    return dict(n=n, vectors=sum(dims.values()), max_shortened=max(s for _, _, s in dims),
                profiles=[[w, d, s, c] for (w, d, s), c in sorted(dims.items())])


def phases(n, pattern):
    # At each added bit, multiply the common Gaussian-integer denominator by 5.
    real, imag, weights = [1], [0], [1]
    for j in range(n):
        a, b = pattern[j % len(pattern)]
        assert a*a+b*b == 25
        re = [a*x-b*y for x, y in zip(real, imag, strict=True)]
        im = [a*y+b*x for x, y in zip(real, imag, strict=True)]
        real, imag = [5*x for x in real]+re, [5*y for y in imag]+im
        weights = [a*a*x for x in weights]+[b*b*x for x in weights]
    assert sum(weights) == 25**n
    assert all(x*x+y*y == 25**n for x, y in zip(real, imag, strict=True))
    return real, imag, weights


def phase_check(n, patterns):
    m = n//2
    words = range(1 << n)
    twists = [phases(n, p) for p in patterns]
    overlaps = [sum(((y & rotate(n, y, j)).bit_count() % 2) << (j-1)
                    for j in range(1, m+1)) for y in words]
    moments, counts = [], Counter()
    for r in range(1 << m):
        row0 = sum((1 << j) | (1 << (n-j)) for j in range(1, m+1) if r >> (j-1) & 1)
        rows = [rotate(n, row0, j) for j in range(n)]
        ranks = [rank(row ^ (d & (1 << j)) for j, row in enumerate(rows)) for d in words]
        counts.update(ranks)
        signs = [1-2*((r & x).bit_count() % 2) for x in overlaps]
        values = []
        for real, imag, weights in twists:
            re = walsh(x*s for x, s in zip(real, signs, strict=True))
            im = walsh(x*s for x, s in zip(imag, signs, strict=True))
            lhs = Fraction(sum((x*x+y*y)**2 for x, y in zip(re, im, strict=True)), 10**(4*n))
            rhs = Fraction(sum(w << (n-k) for w, k in zip(weights, ranks, strict=True)), 50**n)
            assert lhs == rhs
            values.append(str(lhs))
        moments.append(values)
    return dict(n=n, matrices=1 << m, diagonal_tests=sum(counts.values()),
                rank_histogram=sorted(counts.items()), phase_tests=len(moments)*len(twists),
                moments_by_matrix=moments)


def slice_words(n, s):
    return [x for x in range(1 << n) if n-2*x.bit_count() == s]


def direct(n, sums):
    # Keep all neighbours. Only at n=7 compress centres by independent row symmetries.
    def rep(x):
        if n < 7:
            return x
        reflected = int(f"{x:0{n}b}"[::-1], 2)
        return min(rotate(n, w, j) for j in range(n) for w in (x, reflected))

    def corr(x):
        row = [1-2*((x >> j) & 1) for j in range(n)]
        return [sum(row[j]*row[(j+t) % n] for j in range(n)) for t in range(1, n)]

    def packed(rows):
        return sum(x << (n*i) for i, x in enumerate(rows))

    layers = [slice_words(n, s) for s in sums]
    words = set().union(*layers)
    correlations = {x: corr(x) for x in words}
    reps = {x: rep(x) for x in words}
    good, centres = [], Counter()
    exact = 0
    for rows in product(*layers):
        total = [sum(col) for col in zip(*(correlations[x] for x in rows), strict=True)]
        if all(t % 8 == 0 for t in total):
            exact += not any(total)
            good.append(packed(rows))
            centres[packed(reps[x] for x in rows)] += 1
    assert centres.keys() <= set(good)
    size = 2*n+1
    mixed = [[0]*size for _ in range(size)]
    nearest = Counter()
    for x, mult in centres.items():
        counts = Counter((x ^ y).bit_count() for y in good)
        assert counts[0] == 1 and all(d % 2 == 0 for d in counts)
        nearest[min(d for d in counts if d)] += mult
        for d, a in counts.items():
            for e, b in counts.items():
                mixed[d//2][e//2] += mult*a*b
    return len(centres), exact, nearest, mixed


@lru_cache(None)
def row_transform(n, s):
    # Encode two half-distances as polynomial exponents. The three syndromes
    # are independent Walsh indices for the centre and its two translates.
    m = n//2
    width, stride = 12*n+1, 2*n+1
    table = [0]*(1 << (3*m))
    layer = slice_words(n, s)
    full = (1 << n)-1
    syndrome = {}
    for x in layer:
        y = x if x.bit_count() % 2 == 0 else x ^ full
        syndrome[x] = sum(((y & rotate(n, y, j)).bit_count() % 2) << (j-1)
                          for j in range(1, m+1))
    for x in layer:
        masks = [(e.bit_count()//2, syndrome[x ^ e]) for e in range(1 << n)
                 if 2*(e & x).bit_count() == e.bit_count()]
        assert len(masks) == comb(n, x.bit_count())
        for (d, b), (e, c) in product(masks, repeat=2):
            table[syndrome[x] | b << m | c << (2*m)] += 1 << (width*(d+stride*e))
    return walsh(table)


def mask_moments(n, sums):
    # Multiply row tables and invert at the all-one target in all three copies.
    width, stride = 12*n+1, 2*n+1
    tables = [row_transform(n, s) for s in sums]
    value = sum((-1)**v.bit_count()*prod(col)
                for v, col in enumerate(zip(*tables, strict=True)))
    value, remainder = divmod(value, len(tables[0]))
    assert not remainder and value >= 0
    # Only the final, nonnegative coefficients are unpacked. Each counts at
    # most 2^(12n) ordered triples and each total half-distance is <= 2n-2.
    result = []
    for _ in range(stride):
        row = []
        for _ in range(stride):
            value, count = divmod(value, 1 << width)
            row.append(count)
        result.append(row)
    assert not value
    return result


def slices(n):
    records = []
    for sums in combinations_with_replacement(range(1, n+1, 2), 4):
        if sum(s*s for s in sums) != 4*n:
            continue
        multiplicity = 16*factorial(4)//prod(factorial(v) for v in Counter(sums).values())
        centres, exact, nearest, mixed = direct(n, sums)
        assert mixed == mask_moments(n, sums)
        count = mixed[0][0]
        assert count == sum(nearest.values())
        assert sum(mixed[0]) == count**2 and sum(map(sum, mixed)) == count**3
        moments = []
        for k in range(1, len(mixed)):
            if mixed[0][k]:
                moments.append(dict(weight=2*k, first_sum=mixed[0][k], second_sum=mixed[k][k]))
        records.append(dict(sums=sums, signed_orderings=multiplicity, mod8=count, exact=exact,
                            centre_representatives=centres, nearest=sorted(nearest.items()),
                            mixed_sha256=digest(mixed), moments=moments))
    assert sum(t["signed_orderings"] for t in records) == 16*sum(d for d in range(1, n+1) if n % d == 0)
    return dict(n=n, layers=records, ordered_mod8=sum(t["mod8"]*t["signed_orderings"] for t in records))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    src = Path(__file__)
    patterns = [[(5, 0)], [(0, 5)], [(3, 4)], [(4, -3), (-3, 4), (3, 4), (0, 5), (5, 0)]]
    report = dict(source_sha256=sha256(src.read_bytes()).hexdigest(),
                  phase_numerators_periodic=patterns, phase_denominator=5,
                  phases=[phase_check(n, patterns) for n in (3, 5, 7, 9, 11)],
                  image_codes=[image_codes(n) for n in range(3, 16, 2)],
                  slices=[slices(n) for n in (3, 5, 7)])
    src.with_suffix(".json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf8")
    print("Ranks, twists", [(c["n"], c["diagonal_tests"], c["phase_tests"]) for c in report["phases"]])
    print("Images", [(c["n"], c["vectors"], c["max_shortened"]) for c in report["image_codes"]])
    for item in report["slices"]:
        print(item["n"], item["ordered_mod8"], [(r["sums"], r["mod8"], r["exact"], r["nearest"])
                                               for r in item["layers"]])
