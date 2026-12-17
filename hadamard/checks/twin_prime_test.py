"""Independent prime-length test by integer convolution and binary exponentiation."""
from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement, product
import json
from math import isqrt
from pathlib import Path


def corr(x):
    return [sum(a*b for a, b in zip(x, x[i:]+x[:i])) for i in range(len(x))]


def power(x, k):
    p = len(x)

    def multiply(a, b):
        z = [0]*(2*p)
        for i, u in enumerate(a):
            if u:
                for j, v in enumerate(b):
                    z[i+j] += u*v
        return [(u+v) % p for u, v in zip(z, z[p:])]

    y = [1]+[0]*(p-1)
    while k:
        if k % 2:
            y = multiply(y, x)
        k //= 2
        if k:
            x = multiply(x, x)
    return y


def test(w, t):
    p = len(w)
    assert sum(w) == t*t and t % p and t % 2 == 0
    u = power(w, (p+1)//2)
    failures = sum((x*x-t*t) % p != 0 for x in u[1:p//2+1])
    assert u[1:] == u[:0:-1]
    if not failures:
        # The zero coefficient follows by summing the squares.
        assert not u[0]
        f = [0]+[1 if x == t % p else -1 for x in u[1:]]
        assert sum(f) == t and corr(f) == list(w)
        return tuple(f), (u[0], failures)
    return None, (u[0], failures)


def small(p):
    tails = {}
    for half in product((1, -1), repeat=p//2):
        f = (0,)+half+half[::-1]
        if sum(f) > 0:
            assert tuple(corr(f)) not in tails
            tails[tuple(corr(f))] = f
    rows = [corr((1,)+x) for x in product((1, -1), repeat=p-1)]
    counts = Counter()
    checked = {}
    for a, b in combinations_with_replacement(rows, 2):
        w = (p-1,)+tuple(-(x+y)//2 for x, y in zip(a[1:], b[1:]))
        s = sum(w)
        if s <= 0 or isqrt(s)**2 != s or isqrt(s) % 2:
            continue
        if w not in checked:
            actual, _ = test(w, isqrt(s))
            assert actual == tails.get(w)
            checked[w] = actual is not None
        counts["yes" if checked[w] else "no"] += 1
    return {"p": p, "row_pairs": len(rows)*(len(rows)+1)//2,
            "positive_even_square_augmentation": dict(counts), "distinct_targets_tested": len(checked)}


def order3452(data):
    p = 863
    assert all(p % d for d in range(2, isqrt(p)+1))
    triples = []
    for t in range(2, isqrt(2*p-1)+1, 4):
        for a in range(1, isqrt(4*p)+1, 2):
            rest = 4*p-2-2*t*t-a*a
            if rest >= a*a and isqrt(rest)**2 == rest and isqrt(rest) % 2:
                triples.append([a, isqrt(rest), t])
    examples = data["order_3452"]["one_front_example_per_sum_triple"]
    assert sorted(triples) == [x["abs_sums"] for x in examples]
    report = []
    for item in examples:
        d = int(item["D_hex"], 16)
        assert d.bit_length() <= p
        seed = [1-2*((d >> j) & 1) for j in range(p)]
        rows = [[x*seed[j-k]*seed[j-3] for j, x in enumerate(seed)] for k in (1, 2)]
        a, b, t = item["abs_sums"]
        assert sorted(abs(sum(x)) for x in rows) == [a, b]
        u, v = map(corr, rows)
        w = [p-1]+[-(x+y)//2 for x, y in zip(u[1:], v[1:])]
        f, (zero, failures) = test(w, t)
        assert f is None and item["exact"] == 0 and item["mod16"] == 1
        report.append({"abs_sums": [a, b, t], "constant_coefficient_mod_p": zero,
                       "failed_pairs_out_of_431": failures})
    return report


if __name__ == "__main__":
    assert __debug__
    source = Path(__file__).with_name("twin_completion.json")
    result = {"source_sha256": {x.name: sha256(x.read_bytes()).hexdigest()
                                for x in (Path(__file__), source)},
              "exhaustive": [small(p) for p in (3, 5, 7, 11)],
              "order3452_samples_only": order3452(json.loads(source.read_text(encoding="utf-8")))}
    text = json.dumps(result, indent=2)+"\n"
    Path(__file__).with_suffix(".json").write_text(text, encoding="utf-8")
    print(text, end="")
