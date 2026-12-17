"""Exact certificates for four rows with the same proper compressions as Turyn rows."""
from hashlib import sha256
from itertools import combinations, product
import json
from math import prod
from pathlib import Path

from twin_completion import divisors, factorization, prime, projection, turyn


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def conv(a, b):
    return [sum(x*b[t-i] for i, x in enumerate(a)) for t in range(len(a))]


def corr_sum(rows):
    return [sum(dot(row, row[t:]+row[:t]) for row in rows) for t in range(len(rows[0]))]


def alternating_boxes(row):
    """Each box and its disjoint negative can be flipped without changing any axial sum."""
    n = len(row)
    primes = list(factorization(n))
    sides = [list(combinations(range(0, n, n//p), 2)) for p in primes]
    parity = [(-1)**i.bit_count() for i in range(2**len(primes))]
    for start in range(n//prod(primes)):
        for axes in product(*sides):
            box = [(start+sum(corner)) % n for corner in product(*axes)]
            if not all(row[x] == row[box[0]]*s for x, s in zip(box, parity, strict=True)):
                continue
            mirror = [(-x) % n for x in box]
            if min(box) >= min(mirror) or not set(box).isdisjoint(mirror):
                continue
            yield tuple(sorted(box+mirror))


def replace(row, v, proper):
    n = len(row)
    assert row[0] == 1 and row[1:] == row[:0:-1]
    gains = [(-2*sum(row[i]*v[i] for i in block), block) for block in alternating_boxes(row)]
    occupied, blocks = set(), []
    for gain, block in sorted(gains, key=lambda item: (-abs(item[0]), item[1])):
        if occupied.isdisjoint(block):
            delta = [0]*n
            for i in block:
                delta[i] = -2*row[i]
            assert all(not any(projection(delta, d)) for d in proper)
            occupied.update(block)
            blocks.append((gain, block))
    assert blocks and 0 not in occupied
    sign = max((-1, 1), key=lambda s: s*dot(row, v)+sum(max(0, s*g) for g, _ in blocks))
    flipped = [i for i, (g, _) in enumerate(blocks) if sign*g > 0]
    result = row.copy()
    for j in flipped:
        for i in blocks[j][1]:
            result[i] *= -1
    assert result != row and result[1:] == result[:0:-1]
    return result, dict(disjoint_pairs=len(blocks), blocks=[b for _, b in blocks],
                        flipped=flipped)


def witness(row, v):
    w = conv(row, v)
    left = dot(w, w)
    right = 4*len(row)*dot(v, v)
    assert left > right
    # A toggle changes <w,row*v> by the sum of the corresponding entries of cost.
    # The test vector v is even, so convolution by v is self-adjoint.
    cost = [-2*t*c for t, c in zip(row, conv(w, v), strict=True)]
    return dict(left=left, right=right), cost


def optional(record, witnesses, costs):
    """Bound the loss in each fixed linear functional for every subset of free toggles."""
    losses = [[max(0, -sum(c[i] for i in b)) for b in record["blocks"]] for c in costs]
    order = sorted(range(record["disjoint_pairs"]), key=lambda i: max(l[i] for l in losses))
    lower = [w["left"] for w in witnesses]
    free = []
    for i in order:
        trial = [z-l[i] for z, l in zip(lower, losses, strict=True)]
        if all(z > 0 and z*z > w["left"]*w["right"] for z, w in zip(trial, witnesses, strict=True)):
            lower = trial
            free.append(i)
    record.update(free=free, lower_inner_products=lower)


def encode(rows):
    return ["".join("+" if x == 1 else "-" for x in row) for row in rows]


def audit(q):
    assert prime(q)
    a, f, _, _ = turyn(q)
    n = len(f)
    proper = divisors(n)[:-1]
    c0 = [1]+f[1:]
    positive = [a, a, c0, [1]+[-z for z in f[1:]]]
    assert corr_sum(positive) == [4*n]+[0]*(n-1)
    v = [n-4*min(j, n-j) for j in range(n)]
    x, front = replace(a, v, proper)
    c, tail = replace(c0, v, proper)
    negative = [x, x, c, [1]+[-z for z in c[1:]]]
    assert all(set(t) == {-1, 1} and t[1:] == t[:0:-1] for t in positive+negative)
    for d in proper:
        rows = [projection(t, d) for t in negative]
        assert rows == [projection(t, d) for t in positive]
        assert corr_sum(rows) == [4*n]+[0]*(d-1)
    errors = corr_sum(negative)[1:]
    assert any(errors) and all(e % 8 == 0 for e in errors)
    tests, costs = zip(*(witness(t, v) for t in negative), strict=True)
    optional(front, tests[:2], costs[:2])
    optional(tail, tests[2:], costs[2:])
    free = len(front["free"])+len(tail["free"])
    assert free > 0
    return dict(n=n, q=q, positive=encode(positive), negative=encode(negative),
                proper_divisors=proper, positive_sums=list(map(sum, positive)),
                nonzero_errors=sum(e != 0 for e in errors), max_abs_error=max(map(abs, errors)),
                witnesses=tests, front=front, tail=tail, certified_quads_at_least=2**free)


def solve():
    files = ("proper_compressions.py", "twin_completion.py", "reflection_pair.py",
             "colour_lift.py", "moment_orbits.py")
    hashes = {file: sha256(Path(__file__).with_name(file).read_bytes()).hexdigest()
              for file in files}
    return dict(source_sha256=hashes, vector="v[j] = n - 4*min(j,n-j)",
                cases=[audit(q) for q in (1429, 1733)])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    data = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf8")
    for case in data["cases"]:
        print(case["n"], case["proper_divisors"], case["positive_sums"], case["witnesses"])
        print([(case[k]["disjoint_pairs"], len(case[k]["free"])) for k in ("front", "tail")],
              case["certified_quads_at_least"])
