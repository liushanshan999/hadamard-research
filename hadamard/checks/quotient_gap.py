"""Exact compression, spectrum and mod-eight checks for four length-15 fibres.

Run from the workspace root with Python assertions enabled:
python -B -X utf8 hadamard/checks/quotient_gap.py
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path


N = 15
ORDER = "ABCC"  # The two C rows are chosen independently.
MARGINS = {
    "A": ((-1, -1, -1), (-1, -1, -3, 1, 1)),
    "B": ((-3, -1, -3), (-1, -3, -3, -1, 1)),
    "C": ((-3, -1, 3), (1, 1, -3, 1, -1)),
}


def compress(x, d):
    return tuple(sum(x[i::d]) for i in range(d))


def corr(x):
    return tuple(sum(a*b for a, b in zip(x, x[t:]+x[:t])) for t in range(len(x)))


def tables(horizontal, vertical):
    # Cell (r,c) is the symbol at i with (i mod 3,i mod 5) = (r,c).
    # Choose plus columns in the first two rows. Column totals force the third.
    r = [(5+v)//2 for v in horizontal]
    c = [(3+v)//2 for v in vertical]
    for a, b in product(combinations(range(5), r[0]), combinations(range(5), r[1])):
        last = [v-(j in a)-(j in b) for j, v in enumerate(c)]
        if not set(last) <= {0, 1} or sum(last) != r[2]:
            continue
        plus = (a, b, tuple(j for j, v in enumerate(last) if v))
        x = tuple(1 if i % 5 in plus[i % 3] else -1 for i in range(N))
        yield x, plus


def leading_minors(r):
    # The residual circulant has eigenvalues 4N - |Xhat(k)|^2. Fraction-free
    # elimination gives the leading minors. They are all positive here.
    a = [[4*N*(i == j)-r[(i-j) % N] for j in range(N)] for i in range(N)]
    prev = 1
    minors = []
    while a:
        pivot = a[0][0]
        minors.append(pivot)
        assert pivot > 0
        b = [[pivot*v-row[0]*w for v, w in zip(row[1:], a[0][1:])] for row in a[1:]]
        assert all(v % prev == 0 for row in b for v in row)
        a = [[v//prev for v in row] for row in b]
        prev = pivot
    return minors


def describe(x, plus):
    r = corr(x)
    mask = 0
    for t in range(1, N//2+1):
        overlap = sum(x[i] == x[(i+t) % N] == 1 for i in range(N))
        lost = x.count(1)-overlap
        assert r[t] == N-4*lost
        mask |= (lost % 2) << (t-1)
    minors = leading_minors(r)
    return dict(signs="".join("+" if v == 1 else "-" for v in x),
                plus_columns=plus, autocorrelation=r, mask=mask,
                spectrum_lt_60=len(minors) == N and min(minors) > 0, leading_minors=minors)


def solve():
    fibres = {name: [] for name in MARGINS}
    lookup = {key: name for name, key in MARGINS.items()}
    inspected = 0
    for x in product((-1, 1), repeat=N):
        inspected += 1
        name = lookup.get((compress(x, 3), compress(x, 5)))
        if name is not None:
            fibres[name].append(x)
    assert inspected == 2**N

    details = {}
    info = {}
    for name, rows in fibres.items():
        tab = dict(tables(*MARGINS[name]))
        assert set(tab) == set(rows)
        entries = [describe(x, tab[x]) for x in rows]
        details.update(zip(rows, entries))
        counts = Counter(e["mask"] for e in entries)
        assert all((e["autocorrelation"][1]-e["autocorrelation"][7]) % 8
                   == 4*(name == "A") for e in entries)
        info[name] = dict(size=len(rows), mask_counts=dict(sorted(counts.items())),
                          spectrum_pass=sum(e["spectrum_lt_60"] for e in entries),
                          rows=entries)
    assert [len(fibres[name]) for name in ORDER] == [15, 5, 3, 3]

    proper = {}
    for d in range(1, N):
        if N % d:
            continue
        compressed = [compress(fibres[name][0], d) for name in ORDER]
        for name, target in zip(ORDER, compressed):
            assert all(compress(x, d) == target for x in fibres[name])
        per_row = [corr(x) for x in compressed]
        total = tuple(map(sum, zip(*per_row)))
        assert total == (4*N,)+(0,)*(d-1)
        proper[d] = dict(compressions=compressed, autocorrelations=per_row, total=total)

    counts = Counter()
    hits = exact = spectral = 0
    for rows in product(*(fibres[name] for name in ORDER)):
        # Recompute all lags from the uncompressed signs without using the masks.
        total = [sum(x[i]*x[(i+t) % N] for x in rows for i in range(N)) for t in range(N)]
        assert total[0] == 4*N and (total[1]-total[7]) % 8 == 4
        for d, data in proper.items():
            assert compress(total, d) == data["total"]
        code = 0
        for x in rows:
            code ^= details[x]["mask"]
        assert all(total[t] % 8 == 4*(1-((code >> (t-1)) & 1)) for t in range(1, 8))
        counts[code] += 1
        spectral += all(details[x]["spectrum_lt_60"] for x in rows)
        hits += all(v % 8 == 0 for v in total[1:])
        exact += all(v == 0 for v in total[1:])
    assert counts == {19: 177, 61: 174, 88: 165, 118: 159}
    assert sum(counts.values()) == spectral == 675 and hits == exact == counts[127] == 0
    return dict(source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(), n=N,
                order=ORDER, rows_inspected=inspected,
                mask_rule="bit t-1 is (15-R(t))/4 mod 2 for 1 <= t <= 7",
                gram_rule="all 15 leading minors of 60 I - circulant(R) are positive",
                proper=proper, fibres=info, ordered_quadruples=sum(counts.values()),
                xor_counts=dict(sorted(counts.items())), required_xor=127,
                lag_1_minus_7_mod8=4, all_rows_spectrum_pass=spectral,
                mod8_hits=hits, exact_hits=exact)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    record = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(record, indent=2)+"\n",
                                                  encoding="utf-8")
    print({k: v for k, v in record.items() if k not in ("proper", "fibres")})
    print({name: data["spectrum_pass"] for name, data in record["fibres"].items()})
