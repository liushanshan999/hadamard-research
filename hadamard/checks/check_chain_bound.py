"""Rebuild the cover by subsets and verify all certificates in the power basis."""
from collections import Counter
from hashlib import sha256
from math import factorial
from pathlib import Path
import json


GRID = ((1, 0), (2, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2))
FULL = 255


def cells(subset):
    return [pt for k, pt in enumerate(GRID) if subset >> k & 1]


def support(subset):
    # Modulo two, a nonconstant local trace tests equality of the level.
    return sum((sum(i in (0, x) and j in (0, y) for i, j in cells(subset)) % 2) << k
               for k, (x, y) in enumerate(GRID))


def connected(subset, dc):
    # In the bipartite incidence graph a cell joins a row and a column.
    groups = [{i} for i in range(6)]
    for x, y in cells(subset) + ([(0, 0)] if dc else []):
        a, b = (next(g for g in groups if i in g) for i in (x, 3+y))
        if a != b:
            a.update(b)
            groups.remove(b)
    return sum(len(g) > 1 for g in groups) == 1


def covers(images, spec=0, occupied=0, chosen=()):
    if spec == FULL:
        assert occupied == FULL
        yield chosen
        return
    remaining = FULL ^ spec
    first = remaining & -remaining
    subset = remaining
    while subset:
        if subset & first and not images[subset] & occupied:
            yield from covers(images, spec | subset, occupied | images[subset], (*chosen, subset))
        subset = (subset-1) & remaining


def names(masks):
    return "".join(str(next(i for i, m in enumerate(masks) if m >> k & 1)) for k in range(8))


def mul(a, b):
    out = Counter()
    for (i, j), x in a.items():
        for (r, s), y in b.items():
            out[i+r, j+s] += x*y
    return out


def size(polyset, spatial):
    total = Counter()
    for i, j in cells(polyset):
        term = {(0, 0): 1}
        for exp, base in ((i, {(0, 0): 3, (1, 0): 1}),
                          (j, {(0, 0): 5, (1, 0): 1, (0, 1): 1})):
            if exp:
                term = mul(term, {**base, (0, 0): base[0, 0]-1})
                if exp == (1 if spatial else 2):
                    term = mul(term, base)
        total.update(term)
    return total


def falling(i, j):
    out = {(0, 0): 1}
    for k in range(i):
        out = mul(out, {(1, 0): 1, (0, 0): -k})
    for k in range(j):
        out = mul(out, {(0, 1): 1, (0, 0): -k})
    return out


def solve():
    folder = Path(__file__).parent
    source = folder/"chain_bound.py"
    record = source.with_suffix(".json")
    data = json.loads(record.read_bytes())
    assert sha256(source.read_bytes()).hexdigest() == data["source_sha256"]
    assert tuple(map(tuple, data["orders"])) == GRID
    images = {x: support(x) for x in range(1, FULL+1)}
    expected = {}
    parity = Counter()
    for blocks in covers(images):
        c = len(blocks)
        parity[c] += 1
        if c < 4:
            continue
        for dc in range(-1, c):
            if all(connected(b, i == dc) for i, b in enumerate(blocks)):
                expected[names(blocks), names([images[b] for b in blocks]), dc] = blocks
    assert parity == {int(k): v for k, v in data["parity_by_components"].items()}
    assert len(expected) == 141
    assert sorted(data["degrees"]) == [[i, j] for i in range(5) for j in range(5-i)]
    for cert in data["certificates"]:
        dc, k = cert["dc"], cert["color"]
        mask = expected.pop((cert["spectral"], cert["physical"], dc))[k]
        polynomial = size(images[mask], True)
        spectrum = size(mask, False)
        spectrum[0, 0] += int(k == dc)
        polynomial.subtract(spectrum)
        polynomial.subtract(spectrum)
        assert min(polynomial.values()) >= 0
        # Multiply by 4! to undo the binomial denominators over the integers.
        recovered = Counter()
        assert len(cert["differences"]) == 15
        for (i, j), x in zip(data["degrees"], cert["differences"]):
            assert type(x) is int and x >= 0
            scale = 24//(factorial(i)*factorial(j))
            recovered.update({k: x*scale*v for k, v in falling(i, j).items()})
        assert all(recovered[k] == 24*polynomial[k] for k in set(recovered) | set(polynomial))
    assert list(expected) == [("01120031", "01121232", 1)]
    assert data["final_case"] == dict(spectral="01120031", physical="01121232", dc=1)
    (last,) = expected.values()
    assert [cells(b) for b in (last[2], last[3])] == [[(0, 2)], [(2, 1)]]
    assert cells(images[last[2]]) == [(0, 2), (1, 2), (2, 2)]
    assert cells(images[last[3]]) == [(2, 1)] and cells(images[last[0]]) == [(1, 0)]
    assert size(images[last[0]], True)[0, 0] == data["zero_sum_support"] == 6
    assert data["final_primes"] == [[3, 5]]
    return dict(source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                certificate_sha256=sha256(record.read_bytes()).hexdigest(),
                parity=dict(sorted(parity.items())), polynomial_identities=len(data["certificates"]),
                residual_case=data["final_case"], zero_sum_support=6)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    result = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
    print(result)
