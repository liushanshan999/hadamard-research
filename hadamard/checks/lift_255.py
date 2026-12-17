"""Full proper-quotient obstructions on C_255. Standard library only.

Run from the workspace root with python -B -X utf8 hadamard/checks/lift_255.py.
The fixed choices certify existence. No random search is required to verify them.
"""

from collections import defaultdict
from hashlib import sha256
from itertools import combinations, product
import json
from math import prod
from pathlib import Path

import lift_blocks as blocks


L = 17
N = 15 * L
HALVES = (tuple(range(0, 16, 2)), (*range(1, 16, 2), 16))

# Each row contains one zero-based index for each of the 17 block fibres.
# Lexicographic order is -1 before +1, with coordinates j=0,...,14.
EXAMPLES = (
    (
        "golay",
        (1, 1, 1, -1, 1, 1, -1, 1, 3, 3, 3, -3, -3, -3, 3, -3, 2),
        (
            (0, 3, 8, 2, 8, 11, 13, 0, 2, 0, 0, 0, 1, 2, 1, 0, 2),
            (2, 4, 2, 4, 3, 2, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 13),
            (1, 2, 1, 0, 0, 2, 0, 1, 0, 2, 0, 0, 1, 2, 1, 2, 2),
            (0, 2, 2, 2, 1, 2, 1, 1, 10, 13, 12, 10, 1, 5, 10, 4, 2),
        ),
        (475822264, 391180, 271578, 30900163),
    ),
    (
        "balanced",
        (1, 1, 1, 2, 2, -2, 1, -1, -2, 3, 4, -3, -4, 4, 3, 4, 3),
        (
            (11, 3, 12, 2, 2, 3, 11, 4, 0, 1, 0, 0, 1, 2, 2, 0, 1),
            (0, 4, 2, 4, 13, 2, 2, 3, 8, 0, 1, 2, 1, 0, 2, 2, 2),
            (1, 0, 2, 1, 1, 1, 2, 1, 0, 1, 5, 4, 0, 2, 2, 5, 4),
            (2, 2, 2, 0, 1, 0, 0, 2, 1, 5, 2, 6, 3, 4, 11, 0, 12),
        ),
        (9141889, 6093976, 5798950, 7757637),
    ),
)


def autocorrelation(x):
    return [sum(a * b for a, b in zip(x, x[t:] + x[:t])) for t in range(len(x))]


def bit_correlation(x):
    mask = sum((v > 0) << j for j, v in enumerate(x))
    n = len(x)
    return [n - 2 * (mask ^ ((mask >> t) | ((mask % (1 << t)) << (n - t)))).bit_count()
            for t in range(n)]


def cyclic_square(p):
    # First square in Z[z], then reduce modulo z^N - 1.
    q = [0] * (2 * N)
    for i, x in enumerate(p):
        q[2 * i] += x * x
        for j in range(i):
            q[i + j] += 2 * x * p[j]
    return [q[i] + q[i + N] for i in range(N)]


def power_certificate(x):
    # R is even, so its convolution square equals its autocorrelation.
    # N * (R^128)[0] = sum_k |Xhat(k)|^256 by Fourier inversion.
    r = autocorrelation(x)
    p = bit_correlation(x)
    assert p == r
    for _ in range(7):
        assert r[1:] == r[:0:-1]
        r = autocorrelation(r)
        p = cyclic_square(p)
        assert p == r
    moment = N * r[0]
    assert 0 < moment < (4 * N)**128
    lo, hi = 0, 4 * N
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if moment < mid**128:
            hi = mid
        else:
            lo = mid
    return dict(power_moment_128=moment, polynomial_moment_128=N * p[0],
                strict_upper_bound=hi)


def contributions(t, signed_label, fibre, choice):
    """Changes in pi_15 relative to the recorded choice, divided by 2."""
    sign = 1 if signed_label > 0 else -1
    for row in fibre:
        delta = [0] * 15
        for j, (x, y) in enumerate(zip(row, fibre[choice], strict=True)):
            delta[(t + L * j) % 15] = sign * (x - y) // 2
        # The two fixed projections force divisibility of the difference
        # polynomial by lcm(Z^3-1,Z^5-1), degree 7 with constant term -1.
        # Thus the first eight entries determine the whole length-15 vector.
        assert all(not any(blocks.compress(delta, d)) for d in (3, 5))
        # Each coordinate of a sum has magnitude <=17, so radix 64 is injective.
        yield sum(value * 64**j for j, value in enumerate(delta[:8]))


def count_row(labels, fibres, choices):
    halves = []
    for positions in HALVES:
        counts = {0: 1}
        for t in positions:
            new = defaultdict(int)
            for delta in contributions(t, labels[t], fibres[t], choices[t]):
                for key, multiplicity in counts.items():
                    new[key + delta] += multiplicity
            counts = new
        assert sum(counts.values()) == prod(len(fibres[t]) for t in positions)
        halves.append(counts)
    left, right = halves
    total = sum(m * right.get(-k, 0) for k, m in left.items())
    return dict(two_quotient_count=prod(map(len, fibres)),
                distinct_half_sums=list(map(len, halves)), full_count=total)


def table_count(row):
    """Reconstruct every block directly from its 3-by-5 margins, without labels."""
    moves = []
    for t in range(L):
        # Use global residues modulo 3 and 5. The factors are coprime to L.
        cells = {(j % 3, j % 5): int(row[j] == 1) for j in range(t, N, L)}
        assert len(cells) == 15
        a = [sum(cells[i, j] for j in range(5)) for i in range(3)]
        b = [sum(cells[i, j] for i in range(3)) for j in range(5)]
        options = []
        for s, u in product(combinations(range(5), a[0]), combinations(range(5), a[1])):
            third = [b[j] - (j in s) - (j in u) for j in range(5)]
            if set(third) <= {0, 1} and sum(third) == a[2]:
                # Last row and column are forced. Keep the eight other cells.
                options.append(sum(((j in subset) - cells[i, j]) * 41**(4 * i + j)
                                   for i, subset in enumerate((s, u)) for j in range(4)))
        assert len(set(options)) == len(options) and 0 in options
        moves.append(options)
    moves.sort(key=len)
    sides = []
    for part in (moves[::2], moves[1::2]):
        counts = {0: 1}
        for options in reversed(part):
            updated = defaultdict(int)
            for delta in options:
                for key, count in counts.items():
                    updated[key + delta] += count
            counts = updated
        sides.append(dict(counts))
    return sum(m * sides[1].get(-k, 0) for k, m in sides[0].items())


def certify(case, columns):
    name, labels, row_indices, expected = case
    if name == "golay":
        assert labels == tuple({1: 1, 2: 3, 3: 2}[abs(x)] * (1 if x > 0 else -1)
                               for x in blocks.golay_labels(4))
    assert len(labels) == L
    for t in range(L):
        assert sum((x == y) - (x == -y) for x, y in zip(labels, labels[t:])) == L * (t == 0)
    counts, rows = [], []
    for i, choices in enumerate(row_indices):
        fibres = [columns[abs(label) - 1][i] for label in labels]
        assert all(sorted(f) == f for f in fibres)
        row = [0] * N
        for t, (label, fibre, choice) in enumerate(zip(labels, fibres, choices, strict=True)):
            row[t::L] = [x if label > 0 else -x for x in fibre[choice]]
        assert len(row) == N and set(row) == {-1, 1}
        rows.append(row)
        count = count_row(labels, fibres, choices)
        count["independent_table_count"] = table_count(row)
        assert count["independent_table_count"] == count["full_count"]
        counts.append(count)
    assert tuple(c["full_count"] for c in counts) == expected
    assert prod(c["two_quotient_count"] for c in counts) == 675**L
    quotients = {}
    for d in range(1, N):
        if N % d:
            continue
        reduced = [blocks.compress(x, d) for x in rows]
        if d in (3 * L, 5 * L):
            assert tuple(reduced) == blocks.interleave(labels, blocks.TEMPLATES[d // L])
        total = list(map(sum, zip(*(autocorrelation(y) for y in reduced), strict=True)))
        assert total == [4 * N] + [0] * (d - 1)
        quotients[d] = dict(rows=reduced, total_autocorrelation=total)
    # The obstruction holds for every pair of prescribed large quotients.
    # Adding the fixed pi_15 only restricts the choices in each block.
    gaps = []
    for label in labels:
        column = columns[abs(label) - 1]
        possible = [{blocks.lag_gap(x) % 8 for x in fibre} for fibre in column]
        assert all(len(g) == 1 for g in possible)
        gaps.append(sum(next(iter(g)) for g in possible) % 8)
    assert gaps == [4] * L
    full = list(map(sum, zip(*(autocorrelation(x) for x in rows), strict=True)))
    assert (full[L] - full[7 * L]) % 8 == sum(gaps) % 8 == 4
    return dict(name=name, signed_labels=labels, row_indices=row_indices,
                witness_rows=["".join("+" if x > 0 else "-" for x in row) for row in rows],
                power_certificates=[power_certificate(row) for row in rows],
                proper_quotients=quotients, fibre_counts=counts, all_quotient_count=prod(expected),
                all_lifts_block_gap_mod8=gaps, witness_total_lag_17=full[L],
                witness_total_lag_119=full[7 * L], all_lifts_gap_mod8=4)


def solve():
    columns, _ = blocks.enumerate_columns()
    return dict(source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                lift_blocks_sha256=sha256(Path(blocks.__file__).read_bytes()).hexdigest(),
                n=N, threshold=4 * N, moment_exponent=128, halves=HALVES,
                label_rule="Signed template number, indexed from 1",
                index_rule="Row then block, zero-based lexicographic fibre index before sign",
                examples=[certify(case, columns) for case in EXAMPLES])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    record = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    for item in record["examples"]:
        print(item["name"], item["all_quotient_count"], item["witness_total_lag_17"],
              item["witness_total_lag_119"],
              [p["strict_upper_bound"] for p in item["power_certificates"]])
