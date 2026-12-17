"""Direct integer autocorrelation counts and translated box certificates.

Run from the workspace root with assertions enabled:
python -B -X utf8 hadamard/checks/proper_walsh.py

The reference check_proper_walsh.json is consulted only after the counts
have been obtained. Its binary-character calculation is not imported here.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, islice, product
import json
from math import gcd, prod
from pathlib import Path

import numpy as np

from twin_completion import divisors, factorization, turyn


HERE = Path(__file__).resolve().parent
LABELS = "AACD"


def mask(row):
    return hex(sum(1 << i for i, v in enumerate(row) if v == -1))


def corr(row):
    n = len(row)
    return tuple(sum(row[i]*row[(i+k) % n] for i in range(n)) for k in range(n))


def compress(row, d):
    return tuple(sum(row[j::d]) for j in range(d))


def reference(n):
    q = 2*n-1
    a, f, d, g = turyn(q)
    rows = dict(A=a, C=[1]+f[1:], D=[1]+[-v for v in f[1:]])
    powers = {k: corr(row) for k, row in rows.items()}
    assert all(set(row) <= {-1, 1} for row in rows.values())
    assert tuple(map(sum, zip(*(powers[k] for k in LABELS)))) == (4*n,)+(0,)*(n-1)
    info = dict(q=q, nonsquare=d, generator=g, masks=[mask(rows[k]) for k in LABELS],
                sums=[sum(rows[k]) for k in LABELS])
    return rows, info


def fibre(row):
    """Fill entire short lines, pruning by the remaining integer margins."""
    n = len(row)
    p, *others = factorization(n)
    step = n//p
    choices = []
    for j, value in enumerate(compress(row, step)):
        positions = tuple(range(j, n, step))
        options = [tuple(-1 if i in neg else 1 for i in positions)
                   for neg in combinations(positions, (p-value)//2)]
        choices.append((positions, options))
    choices.sort(key=lambda item: len(item[1]))
    margins = {(d, j): v for d in (n//l for l in others)
               for j, v in enumerate(compress(row, d))}
    constraints = [[(i, (d, j % d)) for i, j in enumerate(line) for d in (n//l for l in others)]
                   for line, _ in choices]
    vacant = {key: n//key[0] for key in margins}
    values = [0]*n

    def fill(depth):
        if depth == len(choices):
            assert not any(margins.values())
            yield tuple(values)
            return
        line, options = choices[depth]
        changes = constraints[depth]
        for _, key in changes:
            vacant[key] -= 1
        for option in options:
            for i, key in changes:
                margins[key] -= option[i]
            if all(abs(margins[key]) <= vacant[key] for _, key in changes):
                values[line[0]::step] = option
                yield from fill(depth+1)
            for i, key in changes:
                margins[key] += option[i]
        for _, key in changes:
            vacant[key] += 1

    yield from fill(0)


def histogram(row):
    n = len(row)
    m = n//2
    proper = {d: compress(row, d) for d in divisors(n)[:-1]}
    base = corr(row)[1:m+1]
    words = fibre(row)
    exact, residues = Counter(), Counter()
    while batch := list(islice(words, 2048)):
        mat = np.asarray(batch, dtype=np.int64)
        for d, target in proper.items():
            assert np.all(mat.reshape(len(batch), n//d, d).sum(axis=1) == target)
        # Compute periodic autocorrelations with signed dot products. The
        # opposite lags agree and the zero lag is always n.
        signals = np.stack([(mat*np.roll(mat, k, axis=1)).sum(axis=1)
                            for k in range(1, m+1)], axis=1)
        assert tuple(signals[0]) == corr(batch[0])[1:m+1]
        exact.update(tuple(map(int, vector)) for vector in signals)
        delta = (signals-base) % 8
        assert np.all((delta == 0) | (delta == 4))
        codes = (delta//4) @ (1 << np.arange(m, dtype=np.int64))
        residues.update(map(int, codes))
    assert base in exact and sum(exact.values()) == sum(residues.values())
    return exact, residues


def integer_pairs(left, right):
    sums = Counter()
    for u, a in left.items():
        for v, b in right.items():
            sums[tuple(x+y for x, y in zip(u, v))] += a*b
    return sums


def pack_residues(histograms):
    # Give the observed lag differences dense indices by adjoining cosets.
    # Pair addition remains XOR. No field decomposition or transform is used.
    elements, index = [0], {0: 0}
    for counts in histograms.values():
        for v in counts:
            if v in index:
                continue
            new = [x ^ v for x in elements]
            assert all(x not in index for x in new)
            index.update((x, i) for i, x in enumerate(new, len(elements)))
            elements.extend(new)
    size = len(elements)
    assert size <= 1 << 15
    out = {}
    for key, counts in histograms.items():
        values = np.zeros(size, dtype=np.int64)
        for x, weight in counts.items():
            values[index[x]] = weight
        assert int(values.sum()) == sum(counts.values())
        out[key] = values
    return out


def pairs(left, right):
    """Explicitly add the weight of each ordered pair to its lag sum."""
    if np.count_nonzero(left) > np.count_nonzero(right):
        left, right = right, left
    out = np.zeros_like(left)
    support = np.flatnonzero(right)
    weights = right[support]
    for i in np.flatnonzero(left):
        # Fixed i acts by a permutation, so each destination is unique.
        out[i ^ support] += left[i]*weights
    assert int(out.sum()) == int(left.sum())*int(right.sum())
    return out


def conditioned(counts, completions, hits):
    assert int(counts @ completions) == hits
    allowed = completions[counts > 0]
    return dict(minimum=int(allowed.min()), maximum=int(allowed.max()),
                fixed_inputs=int(counts.sum()),
                fixed_inputs_without_completion=int(counts[completions == 0].sum()))


def small(n):
    rows, info = reference(n)
    exact, residues, sizes = {}, {}, {}
    for key, row in rows.items():
        exact[key], residues[key] = histogram(row)
        sizes[key] = dict(cardinality=sum(exact[key].values()), outputs=len(residues[key]),
                          integer_outputs=len(exact[key]))
    total = prod(sizes[k]["cardinality"] for k in LABELS)
    # All table entries and dot products count subsets of this product.
    assert total < 2**63 and n <= 51
    hist = pack_residues(residues)
    pair = {k: pairs(hist[k[0]], hist[k[1]]) for k in ("AA", "AC", "AD", "CD")}
    hits = int(pair["AA"] @ pair["CD"])
    assert 0 < hits <= total
    one = {a: conditioned(hist[a], pairs(hist[b], pair[cd]), hits)
           for a, b, cd in (("A", "A", "CD"), ("C", "D", "AA"), ("D", "C", "AA"))}
    two = {ab: conditioned(pair[ab], pair[cd], hits)
           for ab, cd in (("AA", "CD"), ("CD", "AA"), ("AC", "AD"), ("AD", "AC"))}
    result = dict(n=n, reference=info, proper_divisors=divisors(n)[:-1], rows=sizes,
                  total=total, hits=hits, packed_bins=len(hist["A"]),
                  mod8_completions_fixing_one=one, mod8_completions_fixing_two=two)
    if n <= 45:
        aa = integer_pairs(exact["A"], exact["A"])
        cd = integer_pairs(exact["C"], exact["D"])
        count = sum(v*cd[tuple(-x for x in u)] for u, v in aa.items())
        assert 0 < count <= hits
        result["exact_hits"] = count
    return result, rows


class Box:
    """Catalogue all tables with a prescribed vector of line sums."""

    def __init__(self, b, t):
        self.points = list(product(range(b), repeat=t))
        self.lines = []
        self.forced = {}
        for axis in range(t):
            lines = defaultdict(list)
            for i, point in enumerate(self.points):
                lines[point[:axis]+point[axis+1:]].append(i)
            for line in lines.values():
                self.forced[line[-1]] = (len(self.lines), line[:-1])
                self.lines.append(line)
        self.interior = [i for i in range(b**t) if i not in self.forced]
        assert len(self.interior) == (b-1)**t and len(self.lines) == t*b**(t-1)
        assert all(j < i for i, (_, prev) in self.forced.items() for j in prev)
        self.groups = {}
        if b**t <= 9:
            for table in product((-1, 1), repeat=b**t):
                self.groups.setdefault(self.signature(table), []).append(table)
            assert all(tuple(group) == self.complete(sums) for sums, group in self.groups.items())
            # Integer form of the uniform-table log-mean lower bound.
            s = b**t
            lhs = prod(len(group)**len(group) for group in self.groups.values())
            assert lhs*(b+1)**(len(self.lines)*(1 << s)) >= 2**(s*(1 << s))

    def signature(self, table):
        return tuple(sum(table[j] for j in line) for line in self.lines)

    @lru_cache(maxsize=None)
    def complete(self, sums):
        # A choice on the interior forces the last point of every axis.
        out = []
        for values in product((-1, 1), repeat=len(self.interior)):
            table = [0]*len(self.points)
            for i, val in zip(self.interior, values):
                table[i] = val
            for i in sorted(self.forced):
                k, prev = self.forced[i]
                table[i] = sums[k]-sum(table[j] for j in prev)
                if abs(table[i]) != 1:
                    break
            else:
                if self.signature(table) == sums:
                    out.append(tuple(table))
        return tuple(out)


def translated(row, offsets, starts, box):
    n = len(row)
    groups = []
    for anchor in range(n):
        table = tuple(row[(anchor+i) % n] for i in offsets)
        group = box.complete(box.signature(table))
        assert table in group
        groups.append(group)
    multiplicity = list(map(len, groups))
    products = [prod(multiplicity[(start+x) % n] for start in starts) for x in range(n)]
    # Verify the average of the logarithms and the maximizing shift exactly.
    peak, shift = max(products), products.index(max(products))
    assert peak**n >= prod(products) == prod(multiplicity)**len(starts)
    alternate = row.copy()
    changed = []
    for start in starts:
        anchor = (start+shift) % n
        indices = [(anchor+i) % n for i in offsets]
        group = groups[anchor]
        if len(group) > 1:
            before = tuple(row[i] for i in indices)
            after = next(table for table in group if table != before)
            assert box.signature(before) == box.signature(after)
            for i, sign in zip(indices, after):
                alternate[i] = sign
            changed.append(anchor)
    assert (alternate != row) == (peak > 1)
    assert all(compress(row, d) == compress(alternate, d) for d in divisors(n)[:-1])
    return dict(anchor_multiplicity_histogram=sorted(Counter(multiplicity).items()),
                translated_products_histogram=sorted(Counter(products).items()),
                shift=shift, certified_rows=peak, replaced_anchors=changed, alternate_mask=mask(alternate))


def boxes(n):
    rows, info = reference(n)
    primes = list(factorization(n))
    records = []
    for b in (2, 3):
        box = Box(b, len(primes))
        steps = [n//p for p in primes]
        offsets = [sum(x*d for x, d in zip(point, steps)) % n for point in box.points]
        axes = [range(0, p-b+1, b) for p in primes]
        starts = [(c+sum(x*d for x, d in zip(point, steps))) % n
                  for c in range(n//prod(primes)) for point in product(*axes)]
        positions = {(x+y) % n for x in starts for y in offsets}
        assert len(positions) == len(starts)*len(offsets)
        tests = {k: translated(row, offsets, starts, box) for k, row in rows.items()}
        if n in (715, 867):
            assert all(test["certified_rows"] > 1 for test in tests.values())
        records.append(dict(b=b, cells=len(offsets), boxes=len(starts), covered=len(positions),
                            uniform_line_sum_groups=len(box.groups) or None, rows=tests))
    return dict(n=n, reference=info, axes=primes, proper_divisors=divisors(n)[:-1], tests=records)


def compare(cases, inputs):
    raw = (HERE/"check_proper_walsh.json").read_bytes()
    check = json.loads(raw)
    assert check["source_sha256"] == sha256((HERE/"check_proper_walsh.py").read_bytes()).hexdigest()
    previous = {r["n"]: r["fibres"] for r in check["cases"] if "fibres" in r}
    assert set(previous) == set(inputs)
    units = {}
    for case in cases:
        n = case["n"]
        other = previous[n]
        # A change of norm-one generator permutes coordinates and all lags
        # by the same unit, including every proper quotient coordinate.
        rows = inputs[n]
        units[n] = next(k for k in range(1, n) if gcd(k, n) == 1 and
                        [mask([rows[label][k*j % n] for j in range(n)]) for label in LABELS]
                        == other["reference"]["masks"])
        for label in rows:
            for field in ("cardinality", "outputs"):
                assert case["rows"][label][field] == other[label][field]
        assert (case["total"], case["hits"]) == (other["total"], other["hits"])
    return dict(check_json_sha256=sha256(raw).hexdigest(), check_source_sha256=check["source_sha256"],
                unit_to_check_coordinates=units)


def run():
    files = ("proper_walsh.py", "twin_completion.py", "reflection_pair.py",
             "colour_lift.py", "moment_orbits.py")
    hashes = {f: sha256((HERE/f).read_bytes()).hexdigest() for f in files}
    cases, inputs = [], {}
    for n in (3, 7, 9, 15, 21, 27, 45, 51):
        case, inputs[n] = small(n)
        cases.append(case)
        print(n, case["hits"], case["total"], case.get("exact_hits"), flush=True)
    tests = [boxes(n) for n in (27, 45, 51, 715, 867)]
    for trial in tests:
        n = trial["n"]
        for test in trial["tests"]:
            if n in inputs:
                complete = next(c["rows"] for c in cases if c["n"] == n)
                assert all(r["certified_rows"] <= complete[k]["cardinality"]
                           for k, r in test["rows"].items())
            print(n, test["b"], [r["certified_rows"] for r in test["rows"].values()], flush=True)
    return dict(command="python -B -X utf8 hadamard/checks/proper_walsh.py",
                source_sha256=hashes, numpy=np.__version__, cases=cases, boxes=tests,
                comparison=compare(cases, inputs))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    result = run()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
