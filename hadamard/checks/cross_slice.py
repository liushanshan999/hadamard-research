"""Exact cross-slice neighbour moments by correlations and polarized Walsh inversion."""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path


def rot(n, x, j):
    j %= n
    return ((x << j) | (x >> (n-j))) & ((1 << n)-1)


def direct(n, source, target):
    words = range(1 << n)
    signs = [[1-2*((x >> j) & 1) for j in range(n)] for x in words]
    corr = [[sum(row[j]*row[(j+t) % n] for j in range(n))
             for t in range(1, n)] for row in signs]

    def good(sums):
        layers = [[x for x in words if sum(signs[x]) == s] for s in sums]
        for a, b, c, d in product(*layers):
            if all((u+v+w+z) % 8 == 0 for u, v, w, z in zip(corr[a], corr[b], corr[c], corr[d])):
                yield a, b, c, d

    # Row rotations permute the entire target layer and preserve each distance.
    rep = [min(rot(n, x, j) for j in range(n)) if n > 3 else x for x in words]
    centres = Counter(tuple(rep[x] for x in rows) for rows in good(source))
    targets = list(good(target))
    histograms = []
    for (a, b, c, d), mult in centres.items():
        counts = Counter(((a ^ x).bit_count(), (b ^ y).bit_count(),
                          (c ^ z).bit_count(), (d ^ v).bit_count()) for x, y, z, v in targets)
        histograms.append((mult, counts))
    return histograms, len(targets)


def walsh(a):
    step = 1
    while step < len(a):
        for start in range(0, len(a), 2*step):
            for i in range(start, start+step):
                a[i], a[i+step] = a[i]+a[i+step], a[i]-a[i+step]
        step *= 2


@cache
def row_tables(n, a, b):
    m = n//2
    words = range(1 << n)

    def syndrome(x):
        y = x ^ ((1 << n)-1) if x.bit_count() % 2 else x
        return sum((((y & rot(n, y, j)).bit_count() & 1) << (j-1)) for j in range(1, m+1))

    B = [syndrome(x) for x in words]
    tables = [defaultdict(lambda: [0]*(1 << m)), defaultdict(lambda: [0]*(1 << (2*m))),
              defaultdict(lambda: [0]*(1 << (3*m)))]
    for x in words:
        if x.bit_count() != a:
            continue
        changes = []
        for e in words:
            w = e.bit_count()
            if 2*(x & e).bit_count() != w+a-b:
                continue
            # Each bit is x^T R_j e. The difference label includes q_j(e).
            polar = sum((((x & (rot(n, e, j) ^ rot(n, e, -j))).bit_count() & 1) << (j-1))
                        for j in range(1, m+1))
            delta = B[e] ^ polar
            assert delta == B[x] ^ B[x ^ e]
            changes.append((w, delta))
        tables[0][()][B[x]] += 1
        for w, delta in changes:
            ix = B[x] | (delta << m)
            tables[1][w,][ix] += 1
            for z, other in changes:
                tables[2][w, z][ix | (other << (2*m))] += 1
    for table in tables:
        for values in table.values():
            walsh(values)
    return tables


def check(n, source, target):
    assert source != target
    for s in (source, target):
        assert len(s) == 4 and all(x % 2 for x in s) and sum(x*x for x in s) == 4*n
    hist, targets = direct(n, source, target)
    centres = sum(mult for mult, _ in hist)
    a = [(n-x)//2 for x in source]
    b = [(n-x)//2 for x in target]
    rows = [row_tables(n, x, y) for x, y in zip(a, b)]
    profiles = list(product(*(range(abs(x-y), min(x+y, 2*n-x-y)+1, 2) for x, y in zip(a, b))))
    assert {w % 2 for w in profiles[0]} == {0, 1}
    m = n//2
    U = (1 << m)-1
    records = []
    for k in range(3):
        size = 1 << (m*(k+1))
        signs = [(-1)**((i & U).bit_count()) for i in range(size)]
        special = [sum(v << (m*j) for j, v in enumerate(label))
                   for label in product((0, U), repeat=k+1)]
        moments = []
        for ws in product(profiles, repeat=k):
            cols = [row[k][tuple(w[i] for w in ws)] for i, row in enumerate(rows)]
            terms = [s*r*t*u*v for s, r, t, u, v in zip(signs, *cols, strict=True)]
            assert terms[0] > 0 and all(terms[j] == terms[0] for j in special)
            count, rem = divmod(sum(terms), size)
            expected = sum(mult*prod(h[w] for w in ws) for mult, h in hist)
            assert not rem and count == expected, (n, ws, count, rem, expected)
            moments.append(count)
        assert sum(moments) == centres*targets**k
        records.append(dict(k=k, coefficients=len(moments), nonzero=sum(bool(t) for t in moments),
                            special_terms=len(special)*len(moments), total=sum(moments),
                            sha256=sha256(json.dumps(moments, separators=(",", ":")).encode()).hexdigest()))
    return dict(n=n, source=source, target=target, centres=centres, representatives=len(hist),
                targets=targets, profiles=len(profiles), moments=records)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    cases = [check(3, (1, 1, 1, 3), (-3, 1, -1, -1)),
             check(5, (1, -1, 3, 3), (3, -3, -1, 1)),
             check(7, (1, 1, 1, 5), (1, 3, -3, -3))]
    src = Path(__file__)
    report = dict(source_sha256=sha256(src.read_bytes()).hexdigest(), cases=cases)
    src.with_suffix(".json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf8")
    for case in cases:
        print(case["n"], case["centres"], case["representatives"], case["targets"],
              [(r["k"], r["coefficients"], r["special_terms"]) for r in case["moments"]])
