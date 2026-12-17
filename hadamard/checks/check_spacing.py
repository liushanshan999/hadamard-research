"""Count paired mod-eight hits from integer autocorrelations, without field arithmetic."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
import json
from math import factorial, gcd, prod
from pathlib import Path


def lag_bits(n, word):
    signs = [1-2*((word >> i) & 1) for i in range(n)]
    bits = 0
    for t in range(1, n//2+1):
        r = sum(x*signs[(i+t) % n] for i, x in enumerate(signs))
        assert (n-r) % 4 == 0
        bits |= ((n-r)//4 % 2) << (t-1)
    return bits


def exact_orders(n):
    # In these examples the frequencies of each exact order form one
    # reflection-doubling orbit. The projector onto orders dividing d
    # folds the bits mod d and repeats them (n/d is odd).
    projectors = {}
    for d in range(1, n+1):
        if n % d:
            continue
        p = sum(1 << j for j in range(0, n, d))
        for m, lower in projectors.items():
            if d % m == 0:
                p ^= lower
        projectors[d] = p
    del projectors[1]
    orbits = {}
    for d in projectors:
        h = next(i for i in range(1, d) if 2**i % d in (1, d-1))
        assert 2*h == sum(gcd(i, d) == 1 for i in range(d))
        orbits[d] = (h, "split" if 2**h % d == 1 else "norm")
    assert sum(h for h, _ in orbits.values()) == n//2
    return orbits, projectors


def classes(n):
    full = (1 << n)-1
    result = Counter()
    for word in range(1 << n):
        reflected = int(f"{word:0{n}b}"[::-1], 2)
        rep = min(((x << j) | (x >> (n-j))) & full
                  for x in (word, reflected, word ^ full, reflected ^ full)
                  for j in range(n))
        result[rep] += 1
    return result


def tests(n, projectors):
    if n <= 9:
        sizes = classes(n)
        for rows in combinations_with_replacement(sorted(sizes), 4):
            orders = 24//prod(factorial(v) for v in Counter(rows).values())
            yield rows, orders*prod(sizes[e] for e in rows)
        return
    a, b, c = projectors.values()
    for e in (0, a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c, (1 << n)-1, 1, 3, 7):
        yield (e, 0, 0, 0), 1
    for rows in ((a, b, c, 0), (a, b, c, a), (1, 0, 1, 0), (3, 0, 7, 0)):
        yield rows, 1


def small(n):
    m = n//2
    full = (1 << n)-1
    target = (1 << (2*m))-1
    bits = [lag_bits(n, w) for w in range(1 << n)]
    orbits, projectors = exact_orders(n)

    @lru_cache(None)
    def active(word):
        result = set()
        for d, p in projectors.items():
            if any((word & (((p << j) | (p >> (n-j))) & full)).bit_count() % 2
                   for j in range(n)):
                result.add(d)
        return result

    @lru_cache(None)
    def single(e):
        return Counter(x | (bits[w ^ e] << m) for w, x in enumerate(bits))

    @lru_cache(None)
    def pair(e, f):
        result = [0] * (target+1)
        for i, u in single(e).items():
            for j, v in single(f).items():
                result[i ^ j] += u*v
        assert sum(result) == 1 << (2*n)
        return result

    # The numerator on each active q-block is q^6 +/- q^3; include
    # both signs even if only one is attainable. Each row's sign is free.
    @lru_cache(None)
    def permitted(support):
        factors = []
        for d, (h, _) in orbits.items():
            q = 1 << h
            factors.append((q**6-q**3, q**6+q**3) if d in support else (q**7-q**3,))
        return {16*prod(v) for v in product(*factors)}

    hist = Counter()
    checked = []
    for rows, multiplicity in tests(n, projectors):
        support = tuple(sorted(set.union(*(active(e) for e in rows))))
        left, right = pair(*rows[:2]), pair(*rows[2:])
        # Four-row target has ones at every lag in both copies.
        hits = sum(u*v for u, v in zip(left, reversed(right), strict=True))
        assert hits in permitted(support)
        hist[support, hits] += multiplicity
        checked.append((rows, support, hits, multiplicity))
    assert len({a for a, _ in hist}) == 1 << len(orbits)
    assert sum(hist.values()) == (1 << (4*n) if n <= 9 else len(checked))
    if n == 3:
        good = [r for r in product(range(8), repeat=4) if sum(bits[w] for w in r) % 2]
        direct = Counter()
        for a, b in product(good, repeat=2):
            direct[tuple(x ^ y for x, y in zip(a, b))] += 1
        for rows, support, hits, _ in checked:
            assert direct[rows] == hits
        assert Counter(direct.values()) == Counter({v: c for (_, v), c in hist.items()})
    return dict(n=n, orbits=orbits, representatives=len(checked),
                ordered_masks=sum(hist.values()), exhaustive=n <= 9,
                cases_sha256=sha256(json.dumps(checked).encode()).hexdigest(),
                counts=[dict(active_orders=a, hits=v, masks=c, upper=max(permitted(a)))
                        for (a, v), c in sorted(hist.items())],
                samples=checked if n == 15 else [])


def pascal():
    path = Path(__file__).with_name("joint_863.json")
    data = json.loads(path.read_bytes())
    assert data["source_sha256"] == sha256(path.with_suffix(".py").read_bytes()).hexdigest()
    q = 1 << 431
    assert data["Q"] == q and data["strict_conditional_denominator"] == 351003
    lower = Fraction(20369764666741872022945, 10**25)
    assert lower * (1 << 3452) < data["joint_count_numerators_over_Q"][0]
    line = [1]+[0]*58
    for i in range(3452):
        for j in range(min(58, i+1), 0, -1):
            line[j] += line[j-1]
    records = []
    for r, expected in ((0, 351003), (54, 347440), (55, 214853), (56, 8897), (57, 153), (58, 2)):
        size = sum(line[1:r+1])
        upper = Fraction(1, 351003)+Fraction(size*(q**3+1), q**4)/lower
        assert 1//upper == expected and (r == 0 or expected*upper < 1)
        records.append(dict(radius=r, nonzero_masks=size, upper=str(upper), denominator=expected))
    return dict(joint_863_sha256=sha256(path.read_bytes()).hexdigest(),
                Q_times_joint_lower=str(lower), bounds=records)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    src = Path(__file__)
    report = dict(source_sha256=sha256(src.read_bytes()).hexdigest(),
                  lengths=[small(n) for n in (3, 5, 7, 9, 15)], n863=pascal())
    src.with_suffix(".json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf8")
    for item in report["lengths"]:
        print(item["n"], item["representatives"], item["ordered_masks"], len(item["counts"]))
    print([(x["radius"], x["denominator"]) for x in report["n863"]["bounds"]])
