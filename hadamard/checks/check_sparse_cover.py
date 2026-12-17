"""Check weighted sparse covering on two full cubes and a two-orbit product."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path


def multiply(n, x, y):
    # The fifth and third cyclotomic polynomials are irreducible over F_2.
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x >> (n-1):
            x ^= (1 << n)-1
        y >>= 1
    return z


def cube(n):
    q = 1 << (n//2)
    full = (1 << n)-1
    words = range(1 << n)
    field = range(q*q)
    proj = [x if x < q*q else x ^ full for x in words]
    mul = [[multiply(n, x, y) for y in field] for x in field]
    conjugates = []
    for x in field:
        y = x
        for _ in range(n//2):
            y = mul[y][y]
        conjugates.append(y)
    scalars = [x for x in field if x == conjugates[x] and x]
    assert len(scalars) == q-1
    norms = [mul[x][conjugates[x]] for x in proj]
    rows = [[1-2*((x >> j) & 1) for j in range(n)] for x in words]
    corr = [[sum(row[j]*row[(j+t) % n] for j in range(n))
             for t in range(1, n)] for row in rows]
    good, exact, reps = set(), [], set()
    for a, b, c, d in product(words, repeat=4):
        lags = [u+v+w+z for u, v, w, z in zip(corr[a], corr[b], corr[c], corr[d])]
        ok = all(t % 8 == 0 for t in lags)
        assert ok == (norms[a] ^ norms[b] ^ norms[c] ^ norms[d] == 1)
        if ok:
            x = a | (b << n) | (c << (2*n)) | (d << (3*n))
            good.add(x)
            if not any(lags):
                exact.append(x)
            if max(a, b, c, d) < q*q:
                reps.add(x)
    assert len(good) == 16*len(reps) == 16*(q**7-q**3)
    return dict(n=n, q=q, mul=mul, norms=norms, scalars=scalars,
                proj=proj, good=good, exact=sorted(exact), reps=reps)


def local(data, masks):
    n, q = data["n"], data["q"]
    reps = sorted(data["reps"])
    labels, vectors, hits = {}, {}, {}
    for e in masks:
        rows = [(e >> (n*i)) & ((1 << n)-1) for i in range(4)]
        v = tuple(data["proj"][x] for x in rows)
        vectors[e] = v
        reduced = sum(x << (n*i) for i, x in enumerate(v))
        f = 0
        for x in rows:
            f ^= data["norms"][x]
        candidates = [tuple(data["mul"][c][x] for x in (*v, f)) for c in data["scalars"]]
        labels[e] = min(candidates) if reduced else None
        # Independently derive the affine equations from the binary columns.
        def value(x):
            a, b, c, d = [data["norms"][(x >> (n*i)) & ((1 << n)-1)] for i in range(4)]
            return a ^ b ^ c ^ d

        polar = [value(e ^ (1 << j)) ^ value(1 << j) ^ f for j in range(4*n)]
        equations = [sum(((c >> j) & 1) << i for i, c in enumerate(polar)) for j in range(n-1)]
        flags = bytes((x ^ reduced) in data["reps"] for x in reps)
        assert all(flag == all(((r & x).bit_count() & 1) == ((f >> i) & 1)
                               for i, r in enumerate(equations)) for x, flag in zip(reps, flags))
        hits[e] = flags
    bits = {e: int.from_bytes(flags, "little") for e, flags in hits.items()}
    joint = {}
    same = incompatible = 0
    for e, t in product(masks, repeat=2):
        joint[e, t] = (bits[e] & bits[t]).bit_count()
        assert (labels[e] == labels[t]) == (bits[e] == bits[t])
        if labels[e] and labels[t] and vectors[e] != vectors[t] and labels[e][:-1] == labels[t][:-1]:
            if labels[e] == labels[t]:
                same += 1
            else:
                assert joint[e, t] == 0
                incompatible += 1
    signatures = Counter(tuple(e for e, flag in zip(masks, col) if flag)
                         for col in zip(*hits.values(), strict=True))
    return dict(labels=labels, joint=joint, signatures=signatures, q=q,
                by_point={x: i for i, x in enumerate(reps)}, hits=hits,
                same=same, incompatible=incompatible)


def check(factors, masks, targets, full):
    L = len(factors)
    assert len(set(masks)) == len(masks)
    parts = [local(d, sorted({e[i] for e in masks})) for i, d in enumerate(factors)]
    spaces = [d["good" if full else "reps"] for d in factors]
    size = prod(map(len, spaces))
    copies = 16**L if full else 1
    assert all(all(y[i] in spaces[i] for i in range(L)) for y in targets)
    label = {e: tuple(c["labels"][t] for c, t in zip(parts, e)) for e in masks}
    q = {e: prod(c["q"] for c, v in zip(parts, lab) if v) for e, lab in label.items()}

    # An exhaustive inverse image of the targets. Each source picks its first mask.
    chosen, reverse = {}, Counter()
    for e in masks:
        for y in targets:
            x = tuple(t ^ z for t, z in zip(y, e))
            if all(z in space for z, space in zip(x, spaces)):
                chosen.setdefault(x, e)
                reverse[e] += 1
    for x, e in chosen.items():
        assert tuple(t ^ z for t, z in zip(x, e)) in targets
    forward = Counter()
    for y in targets:
        reduced = [sum(d["proj"][(z >> (i*d["n"])) & ((1 << d["n"])-1)] << (i*d["n"])
                       for i in range(4)) for d, z in zip(factors, y)]
        indices = [c["by_point"][z] for c, z in zip(parts, reduced)]
        for e in masks:
            if all(c["hits"][t][i] for c, t, i in zip(parts, e, indices)):
                forward[e] += 1
    assert forward == reverse
    count = Counter(chosen.values())
    covered = len(chosen)
    assert 0 < covered < size
    weights = {e: q[e]*count[e] for e in masks}
    # Direct sum of (|M|D)^2, grouping only points with identical hit lists.
    second = 0
    for sig in product(*(c["signatures"].items() for c in parts)):
        degree = sum(weights.get(e, 0) for e in product(*(s for s, _ in sig)))
        second += copies*prod(m for _, m in sig)*degree**2

    pairs = weighted = fibers = 0
    matches = Counter()
    for e in masks:
        active = [i for i, v in enumerate(label[e]) if v]
        for pick in product((0, 1), repeat=len(active)):
            S = [j for j, yes in zip(active, pick) if yes]
            mass = sum(count[t] for t in masks if all(label[t][i] == label[e][i] for i in S))
            assert mass*prod(parts[i]["q"] for i in S) <= size*(1 << len(S))
            fibers += 1
        for t in masks:
            common = prod(parts[i]["q"] for i in active if label[t][i] == label[e][i])
            both = copies*prod(c["joint"][x, y] for c, x, y in zip(parts, e, t))
            assert both*q[e]*q[t] <= size*(1 << L)*common
            matches[common] += 1
            pairs += both*weights[e]*weights[t]
            weighted += common*count[e]*count[t]
    assert second == pairs <= (1 << L)*size*weighted <= 6**L*covered*size**2
    at_targets = sum(weights[e]*reverse[e] for e in masks)
    cost = sum(Fraction(1, x) for x in q.values())
    squares = sum(q[e]*count[e]**2 for e in masks)
    assert covered**2 <= cost*squares and squares <= at_targets
    assert at_targets**2 <= len(targets)*second
    assert covered**3 <= len(targets)*6**L*size**2*cost**2
    if L == 2:
        assert parts[1]["same"] and parts[1]["incompatible"]
        assert count[0, 33] and count[0, 429] and set(matches) == {1, 2, 4, 8}
    return dict(lengths=[c["n"] for c in factors], full_cubes=full, size=size,
                targets=len(targets), masks=len(masks), covered=covered, chosen_masks=len(count),
                nontrivial_same_label=[c["same"] for c in parts],
                proportional_incompatible=[c["incompatible"] for c in parts],
                fiber_tests=fibers, ordered_pairs_by_common_q=sorted(matches.items()),
                reverse_edges=sum(reverse.values()), cost=str(cost), second_numerator=second,
                second=str(Fraction(second, size**3)), second_bound=str(Fraction(6**L*covered, size)),
                coverage_cube=str(Fraction(covered, size)**3),
                coverage_bound=str(Fraction(len(targets)*6**L, size)*cost**2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    small, large = cube(3), cube(5)
    results = []
    for d, radius, stride in ((small, 3, 131), (large, 2, 10007)):
        masks = [(e,) for e in range(1 << (4*d["n"])) if e.bit_count() <= radius]
        results.append(check([d], masks, {(x,) for x in d["exact"][::stride]}, True))
    # In F_16 the scalar 13 lies in F_4. The last two vectors have zero norm sum.
    masks = list(product((0, 1, 2, 9), (0, 1, 13, 33, 429)))
    targets = set(product(sorted(small["reps"])[::17], sorted(large["reps"])[::977]))
    targets.add((1, 1 << 10))
    results.append(check([small, large], masks, targets, False))
    src = Path(__file__)
    report = dict(source_sha256=sha256(src.read_bytes()).hexdigest(), cases=results)
    src.with_suffix(".json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf8")
    for c in results:
        print(c["lengths"], c["size"], c["covered"], c["fiber_tests"], c["second"])
