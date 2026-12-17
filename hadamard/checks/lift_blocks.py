"""Exact checks for the two prescribed quotients of length 15L.

From the workspace root run python -B -X utf8 hadamard/checks/lift_blocks.py.
No external data or third-party modules are required.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path


# Each outer tuple lists the four columns. Each column lists four rows.
TEMPLATES = {
    3: (
        ((-1, -1, -1), (-3, -1, -3), (-3, -1, 3), (-3, -1, 3)),
        ((-3, -1, -3), (1, 1, 1), (-1, -3, 3), (1, 3, -3)),
        ((-3, -1, 3), (-1, -3, 3), (1, 3, 3), (1, 1, 1)),
        ((-3, -1, 3), (1, 3, -3), (1, 1, 1), (-1, -3, -3)),
    ),
    5: (
        ((-1, -1, -3, 1, 1), (-1, -3, -3, -1, 1), (1, 1, -3, 1, -1), (1, 1, -3, 1, -1)),
        ((-1, -3, -3, -1, 1), (-1, 3, 1, 1, -1), (1, 1, -1, 1, -3), (-1, -1, 1, -1, 3)),
        ((1, 1, -3, 1, -1), (1, -1, 1, -3, 1), (1, -1, 1, 3, 3), (-1, -1, 1, 1, 3)),
        ((1, 1, -3, 1, -1), (-1, 1, -1, 3, -1), (1, 1, -1, -1, 3), (-3, -1, 1, -1, -3)),
    ),
}


def compress(row, d):
    assert len(row) % d == 0
    return tuple(sum(row[i::d]) for i in range(d))


def correlation(x, y, t):
    return sum(a*y[(i+t) % len(y)] for i, a in enumerate(x))


def gram(columns):
    d = len(columns[0][0])
    values = [[[sum(correlation(x, y, t) for x, y in zip(left, right, strict=True))
                for t in range(d)] for right in columns] for left in columns]
    assert all(values[i][j][t] == 60*(i == j and t == 0)
               for i, j, t in product(range(4), range(4), range(d)))
    return values


def transform(x, sign, direction, shift):
    return tuple(sign*x[(direction*i+shift) % len(x)] for i in range(len(x)))


def equivalent(base, rows):
    for name, family in zip("ABC", base, strict=True):
        if len(family) != len(rows):
            continue
        for args in product((1, -1), (1, -1), range(15)):
            if {transform(x, *args) for x in family} == set(rows):
                return (name, *args)
    raise AssertionError("No signed dihedral equivalence")


def lag_gap(x):
    return correlation(x, x, 1)-correlation(x, x, 7)


def enumerate_columns():
    margins = [list(zip(c3, c5, strict=True))
               for c3, c5 in zip(TEMPLATES[3], TEMPLATES[5], strict=True)]
    fibres = {key: [] for column in margins for key in column}
    for x in product((-1, 1), repeat=15):
        key = compress(x, 3), compress(x, 5)
        if key in fibres:
            fibres[key].append(x)
    columns = [[fibres[key] for key in column] for column in margins]
    base = columns[0][:3]
    assert list(map(len, base)) == [15, 5, 3]
    report = []
    for col in columns:
        maps = [equivalent(base, fibre) for fibre in col]
        assert sorted(m[0] for m in maps) == list("ABCC")
        gaps = [Counter(lag_gap(x) % 8 for x in fibre) for fibre in col]
        assert all(gap == {4*(m[0] == "A"): len(fibre)}
                   for gap, m, fibre in zip(gaps, maps, col, strict=True))
        totals = Counter(sum(map(lag_gap, rows)) for rows in product(*col))
        assert sum(totals.values()) == 675 and all(t % 8 == 4 for t in totals)
        report.append(dict(choices=list(map(len, col)), signed_dihedral_maps=maps,
                           row_gap_mod8=gaps, quadruple_gap_counts=dict(sorted(totals.items())),
                           quadruples=sum(totals.values())))
    return columns, report


def golay_labels(k):
    a = b = (1,)
    for _ in range(k):
        a, b = a+b, a+tuple(-x for x in b)
    g = 2**k
    labels = tuple((x+y)//2+2*((x-y)//2) for x, y in zip(a, b, strict=True))+(3,)
    for t in range(g+1):
        assert sum(a[i]*a[i+t]+b[i]*b[i+t] for i in range(g-t)) == 2*g*(t == 0)
        # A label +/-j denotes the signed j-th coordinate vector.
        assert sum((x == y)-(x == -y) for x, y in zip(labels, labels[t:])) == (g+1)*(t == 0)
    return labels


def interleave(labels, blocks):
    length = len(labels)
    d = len(blocks[0][0])
    rows = [[0]*(length*d) for _ in range(4)]
    for t, label in enumerate(labels):
        for r, x in enumerate(blocks[abs(label)-1]):
            rows[r][t::length] = [a if label > 0 else -a for a in x]
    return tuple(map(tuple, rows))


def example(k, columns):
    labels = golay_labels(k)
    length = len(labels)
    n = 15*length
    assert length % 2 == 1
    rows = interleave(labels, [[fibre[0] for fibre in col] for col in columns])
    assert all(len(x) == n and set(x) == {-1, 1} for x in rows)
    for d, templates in TEMPLATES.items():
        assert tuple(compress(x, d*length) for x in rows) == interleave(labels, templates)
    choices = [prod(len(columns[abs(j)-1][r]) for j in labels) for r in range(4)]
    assert prod(choices) == 675**length
    # Compute the full autocorrelation directly from the signs, then check
    # every quotient separately by computing correlations after compression.
    total = tuple(sum(correlation(x, x, t) for x in rows) for t in range(n))
    gap = total[length]-total[7*length]
    block_gap = sum(lag_gap(x[t::length]) for x in rows for t in range(length))
    assert gap == block_gap and gap % 8 == 4
    assert sum(sum(x)**2 for x in rows) == 4*n
    covered, outside, failures = [], [], {}
    for d in range(1, n):
        if n % d:
            continue
        protected = any((p*length) % d == 0 for p in TEMPLATES)
        (covered if protected else outside).append(d)
        quotient = [compress(x, d) for x in rows]
        values = tuple(sum(correlation(x, x, t) for x in quotient) for t in range(d))
        assert values == compress(total, d)
        if values != (4*n,)+(0,)*(d-1):
            assert not protected
            t = next(t for t, v in enumerate(values) if v != 4*n*(t == 0))
            failures[d] = dict(lag=t, value=values[t], target=4*n*(t == 0))
    signs = ["".join("+" if v == 1 else "-" for v in x) for x in rows]
    return dict(k=k, g=2**k, L=length, n=n, signed_column_labels=labels,
                row_choices=choices, quadruples=prod(choices), prescribed=[3*length, 5*length],
                covered_proper_divisors=covered, unprescribed_proper_divisors=outside,
                full_proper_coverage=not outside, sample_quotient_failures=failures,
                sample_rows=signs, sample_rows_sha256=sha256("".join(signs).encode("ascii")).hexdigest(),
                sample_row_sums=list(map(sum, rows)), sample_lag_L=total[length],
                sample_lag_7L=total[7*length], sample_gap=gap, block_gap=block_gap, gap_mod8=gap % 8)


def solve():
    products = {d: gram(templates) for d, templates in TEMPLATES.items()}
    columns, details = enumerate_columns()
    return dict(source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                templates_by_column=TEMPLATES, column_gram=products, column_gram_entries=16*(3+5),
                inspected_rows=2**15, columns=details,
                map_rule="[base,s,e,h] denotes x'(i)=s*x_base(e*i+h) on C15",
                coverage_rule="All d dividing 3L or 5L are forced. Other d are checked only for the sample.",
                rows_hash_rule="SHA256 of the four ASCII +/- strings concatenated without separators",
                examples=[example(k, columns) for k in range(1, 7)])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    record = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(record, indent=2)+"\n", encoding="utf-8")
    print(record["source_sha256"], record["column_gram_entries"], record["inspected_rows"])
    for case in record["examples"]:
        print(case["n"], case["gap_mod8"], case["unprescribed_proper_divisors"],
              case["sample_quotient_failures"])
