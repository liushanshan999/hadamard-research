"""Classical Turyn pairs: compare actual row stabilizers with digit differences."""
from collections import Counter
from hashlib import sha256
import json
from math import gcd
from pathlib import Path

from reflection_pair import doubling, prime
from twin_completion import factorization, turyn


def powers(limit):
    for ell in range(3, limit+1, 2):
        if not prime(ell):
            continue
        a, q = 1, ell
        while q <= limit:
            if q % 4 == 1:
                yield ell, a, q
            a, q = a+1, q*ell


def compare(ell, a, q):
    n, h = (q+1)//2, (ell-1)//2
    units = [x for x in range(1, n) if gcd(x, n) == 1]
    expected = sorted({s*pow(ell, i, n) % n for i in range(a) for s in (1, -1)})
    assert len(expected) == 2*a

    # Integer binomial recursion, independent of Lucas's digit criterion.
    choose = 1
    support = []
    for j in range(n):
        if choose % ell:
            support.append(j)
        choose = choose*(n-1-j)//(j+1)
    assert len(support) == (h+1)**a
    assert all(all(j//ell**i % ell <= h for i in range(a)) for j in support)
    counts = Counter(i-j for i in support for j in support)
    for t in range(1-n, n):
        v, weight = t, 1
        for i in range(a):
            digit = (v+h) % ell-h
            v = (v-digit)//ell
            weight *= h+1-abs(digit)
        assert v == 0 and counts[t] == weight
    maximum = h*(h+1)**(a-1)
    extremal = sorted(t for t in counts if t and counts[t] == maximum)
    assert extremal == sorted(s*ell**i for i in range(a) for s in (1, -1))
    assert max(counts[t] for t in counts if t) == maximum
    cyclic = [counts[t]+counts[t-n] for t in range(1, n)]
    assert max(cyclic) == maximum+1
    peaks = [t for t, z in enumerate(cyclic, 1) if z == maximum+1]
    assert peaks == (expected if a >= 2 else list(range(1, n)))

    # Test all unit actions on the support and the two parity classes.
    index = {j: j % 2 for j in support}
    offset = (n-1)//2

    def preserves(k):
        c = (offset*(1-k)) % n
        if c not in index:
            return False
        return all(index.get((k*j+c) % n) == ((j+c) % 2) for j in support)

    assert [k for k in units if preserves(k)] == expected
    record = {"q": q, "n": n, "ell": ell, "a": a, "support": len(support),
              "max_nonzero_difference_count": maximum, "cyclic_peak_count": len(peaks),
              "pair_group": expected}
    if a == 1 or q in (49, 125):
        front, tail, _, _ = turyn(q)
        front_group, tail_group, exact_group = [], [], []
        for k in units:
            if all(front[k*i % n] == x for i, x in enumerate(front)):
                front_group.append(k)
            s = tail[1]*tail[k]
            if all(tail[k*i % n] == s*x for i, x in enumerate(tail)):
                tail_group.append(k)
                if s == 1:
                    exact_group.append(k)
        assert tail_group == expected and set(tail_group) <= set(front_group)
        assert len(exact_group) == (a if h % 2 else 2*a)
        factors = factorization(n)
        p = max(factors)
        rigid = len(factors) == 1 or (sum(factors.values()) == 2 and n != 15) or p > 2*(n//p)
        if q != 29:
            assert front_group == expected
        if q == 29:
            assert front_group == [1, 4, 11, 14] and expected == [1, 14]
        if a == 1:
            half = [v for v in range(1, 2*n, 2) if gcd(v, n) == 1]
            stabilizer = sorted(v % n for v in half if all(v*t % (4*n) < 2*n for t in half))
            assert front_group == stabilizer
            record.update(half_interval_group=stabilizer)
        record.update(front_group=front_group, tail_exact_group=exact_group,
                      distinct_fronts=len(units)//len(front_group), theorem_A=rigid,
                      H=len(doubling(n)))
    return record


def solve():
    names = ("twin_multipliers.py", "twin_completion.py", "reflection_pair.py",
             "colour_lift.py", "moment_orbits.py")
    rows = [compare(*args) for args in sorted(powers(2000), key=lambda v: v[2])]
    actual = [x for x in rows if "front_group" in x]
    return {"source_sha256": {s: sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
                              for s in names},
            "q_limit": 2000, "binomial_support_tests": len(rows),
            "direct_field_tests": len(actual), "rigid_field_tests": sum(x["theorem_A"] for x in actual),
            "half_interval_tests": sum("half_interval_group" in x for x in actual),
            "distinct_fronts_in_field_tests": sum(x["distinct_fronts"] for x in actual),
            "extra_front_symmetries_in_field_tests": [x["q"] for x in actual
                                                      if x["front_group"] != x["pair_group"]],
            "distinct_fronts_in_rigid_tests": sum(x["distinct_fronts"] for x in actual if x["theorem_A"]),
            "records": rows}


if __name__ == "__main__":
    assert __debug__
    result = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print({k: v for k, v in result.items() if k not in ("source_sha256", "records")})
