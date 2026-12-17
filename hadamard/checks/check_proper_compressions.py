"""Read the sign certificates without importing the generator or finite field code."""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def bits(row):
    return sum(1 << i for i, x in enumerate(row) if x < 0)


def rotate(w, k, n):
    return (w >> k) | ((w & ((1 << k)-1)) << (n-k))


def correlations(rows):
    n = len(rows[0])
    codes = list(map(bits, rows))
    return [sum(n-2*(w ^ rotate(w, k, n)).bit_count() for w in codes) for k in range(n)]


def gram(rows):
    # Williamson array, valid here because the reference rows are even.
    n = len(rows[0])
    patterns = ((1, 2, 3, 4), (-2, 1, -4, 3), (-3, 4, 1, -2), (-4, -3, 2, 1))
    codes = {s*i: bits([s*v for v in row]) for i, row in enumerate(rows, 1) for s in (-1, 1)}
    matrix = [sum(rotate(codes[v], t, n) << (j*n) for j, v in enumerate(pattern))
              for pattern in patterns for t in range(n)]
    checked = 0
    for i, a in enumerate(matrix):
        for b in matrix[:i]:
            assert (a ^ b).bit_count() == 2*n
            checked += 1
    return checked


def compress(row, d):
    sums = [0]*d
    for j, x in enumerate(row):
        sums[j % d] += x
    return sums


def roots(row):
    """Invert a fixed root by averaging over cyclic subgroups, one prime at a time."""
    n = len(row)
    factors = [p for p in range(2, n+1) if n % p == 0 and all(p % j for j in range(2, p))]
    pieces = [[n*x for x in row]]
    for p in factors:
        components = []
        for initial in pieces:
            prev = initial
            step = p
            while n % step == 0:
                length = n//step
                sums = compress(initial, length)
                assert all(v % step == 0 for v in sums)
                avg = [v//step for v in sums]*step
                components.append([x-y for x, y in zip(prev, avg)])
                prev = avg
                step *= p
            components.append(prev)
        pieces = [v for v in components if any(v)]
    assert [sum(b) for b in zip(*pieces)] == [n*x for x in row]
    found = []
    for signs in product((-1, 1), repeat=len(pieces)-1):
        v = [sum(x*s for x, s in zip(b, (1, *signs))) for b in zip(*pieces)]
        if v[0] or any(abs(z) != n for z in v[1:]):
            continue
        g = [z//n for z in v]
        assert g[1:] == g[:0:-1]
        if g != row:
            assert all(sum((x*y-g[i]*g[(i+t) % n])
                           for i, (x, y) in enumerate(zip(row, row[t:]+row[:t]))) == 0
                       for t in range(n))
        found.append(g)
    assert row in found
    return dict(trials=2**(len(pieces)-1), pairs=len(found))


def toggle_cert(row, amended, cert, proper):
    n = len(row)
    used = set()
    current = row.copy()
    blocks = cert["blocks"]
    assert len(blocks) == cert["disjoint_pairs"]
    for j, block in enumerate(blocks):
        assert block and set(block) == {(-i) % n for i in block}
        assert len(block) == len(set(block)) and 0 not in block and used.isdisjoint(block)
        used.update(block)
        for d in proper:
            assert Counter(i % d for i in block if row[i] > 0) == Counter(
                i % d for i in block if row[i] < 0)
        if j in cert["flipped"]:
            for i in block:
                current[i] *= -1
    assert current == amended
    for key in ("flipped", "free"):
        assert len(set(cert[key])) == len(cert[key]) and set(cert[key]) <= set(range(len(blocks)))


def margin(row, cert, j, entry):
    n = len(row)
    v = [n-4*abs(i) for i in range(-(n//2), n//2+1)]
    # A cyclic shift of the printed vector leaves the quadratic form unchanged.
    w = [sum(row[i]*v[(k-i) % n] for i in range(n)) for k in range(n)]
    left, right = sum(x*x for x in w), 4*n*sum(x*x for x in v)
    assert entry == dict(left=left, right=right)
    fixed = left
    for b in cert["free"]:
        delta = sum(-2*row[i]*sum(w[k]*v[(k-i) % n] for k in range(n))
                    for i in cert["blocks"][b])
        fixed += min(0, delta)
    assert fixed == cert["lower_inner_products"][j] and fixed > 0
    assert fixed**2 > left*right > 0
    return fixed**2-left*right


def audit(case):
    n = case["n"]
    proper = [d for d in range(1, n) if n % d == 0]
    assert proper == case["proper_divisors"]
    assert case["q"] == 2*n-1
    ref, other = [[[{"+": 1, "-": -1}[c] for c in word] for word in case[key]]
                  for key in ("positive", "negative")]
    for rows in (ref, other):
        assert len(rows) == 4 and rows[0] == rows[1]
        assert all(len(r) == n and r[0] == 1 and r[1:] == r[:0:-1] for r in rows)
        assert rows[3][1:] == [-x for x in rows[2][1:]]
        assert list(map(sum, rows)) == case["positive_sums"]
    assert correlations(ref) == [4*n]+[0]*(n-1)
    error = correlations(other)[1:]
    assert all(x % 8 == 0 for x in error) and any(error)
    assert max(map(abs, error)) == case["max_abs_error"]
    assert sum(x != 0 for x in error) == case["nonzero_errors"]
    gaps = []
    for i, (x, y) in enumerate(zip(ref, other)):
        assert all(compress(x, d) == compress(y, d) for d in proper)
        cert = case["front" if i < 2 else "tail"]
        toggle_cert(x, y, cert, proper)
        gaps.append(margin(y, cert, i % 2, case["witnesses"][i]))
    free = sum(len(case[key]["free"]) for key in ("front", "tail"))
    assert case["certified_quads_at_least"] == 2**free
    pairs = [roots([0]+r[2][1:]) for r in (ref, other)]
    assert all(p["pairs"] == 1 for p in pairs)
    return dict(n=n, gram_pairs=gram(ref), proper=proper, signs=pairs,
                min_squared_gap=min(gaps), certified_quads_at_least=2**free,
                first_error=next([i, x] for i, x in enumerate(error, 1) if x))


def small():
    # At n=15 both distinct directions also have a matching orientation.
    f = [0]+[1 if c == "+" else -1 for c in "--++-++++-++--"]
    direct = []
    for tail in product((-1, 1), repeat=6):
        g = [0, -1, *tail, *reversed(tail), -1]
        if all(sum(f[i]*f[i-t] for i in range(15)) == sum(g[i]*g[i-t] for i in range(15))
               for t in range(15)):
            direct.append(g)
    assert len(direct) == roots(f)["pairs"] == 2
    same = [g for h in direct for g in (h, [-z for z in h])
            if all(compress(g, d) == compress(f, d) for d in (1, 3, 5))]
    assert len(same) == 2 and f in same
    return dict(n=15, pairs=2, oriented_same_compressions=same)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    here = Path(__file__)
    source = here.with_name("proper_compressions.json")
    data = json.loads(source.read_bytes())
    for name, value in data["source_sha256"].items():
        assert digest(here.with_name(name)) == value
    assert [c["n"] for c in data["cases"]] == [715, 867]
    result = dict(source_sha256=digest(here), certificate_sha256=digest(source),
                  small=small(), cases=[audit(c) for c in data["cases"]])
    here.with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
    print(result["small"], result["cases"])
