"""Check the two-prime rigidity statement using independent exact projections."""
from collections import defaultdict
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

from reflection_pair import direct_correlations, gram_check, prime, recover, row
from twin_completion import pair, turyn


def square_target(a):
    n = len(a)
    return tuple((2*n-1)*(i == 0)-x for i, x in enumerate(direct_correlations(a)))


def signed_projections(f, r, p):
    """Given a root, test all signs with order p fixed. No field extraction."""
    n = r*p
    assert len(f) == n and prime(r) and prime(p) and 2 < r < p
    trivial = sum(f)
    rx = [r*sum(f[i::r])-trivial for i in range(r)]
    py = [p*sum(f[j::p])-trivial for j in range(p)]
    assert any(py)
    mixed = [n*z-trivial-rx[i % r]-py[i % p] for i, z in enumerate(f)]
    results = {}
    w = direct_correlations(f)
    for t, a, b in product((1, -1), repeat=3):
        nums = [t*trivial+a*rx[i % r]+py[i % p]+b*z for i, z in enumerate(mixed)]
        if any(x % n for x in nums):
            continue
        g = [x//n for x in nums]
        assert not g[0] and all(abs(x) == 1 for x in g[1:]) and g[1:] == g[:0:-1]
        assert direct_correlations(g) == w
        results[pair(g)] = (g, (t, a, b))
    return results


def exhaustive15():
    # All symmetric tails up to overall sign and all symmetric fronts with A(0)=1.
    table = defaultdict(dict)
    for half in product((1, -1), repeat=6):
        f = [0, 1, *half, *half[::-1], 1]
        table[tuple(direct_correlations(f))][pair(f)] = f
    witnesses = []
    for i in range(128):
        a = row(i, 15)
        expected = table.get(square_target(a), {})
        possible, _, exact = recover(a, a)
        assert exact == set(expected)
        if not exact:
            continue
        f = next(iter(expected.values()))
        projected = signed_projections(f, 3, 5)
        assert set(projected) == exact and len(exact) == 2
        g, signs = next(v for key, v in projected.items() if key != pair(f))
        assert signs == (1, 1, -1)
        h = [(x-y)//2 for x, y in zip(f, g)]
        k = [(x+y)//2 for x, y in zip(f, g)]
        assert all(bool(z) == (j % 3 != 0 and j % 5 != 0) for j, z in enumerate(h))
        assert all(sum(h[j::d]) == 0 for d in (3, 5) for j in range(d))
        assert k[3] == -k[5] and all(z == k[3]*((j % 3 == 0)-(j % 5 == 0))
                                   for j, z in enumerate(k))
        compressed = [sum(a[j::5]) for j in range(5)]
        assert abs(sum(a)) == 5 and abs(sum(f)) == 2
        assert all((x-compressed[0])**2 == 4 for x in compressed[1:])
        witnesses.append({"front_code": i, "front": "".join("1" if x > 0 else "-" for x in a),
                          "mod16": len(possible), "exact_pairs": sorted(exact),
                          "second_root_signs_order_1_3_5_15": [1, 1, 1, -1],
                          "H": h, "K": k, "A_compressed_mod5": compressed,
                          "gram_counts": [gram_check([a, a, row(c, 15), row(d, 15)])
                                          for c, d in sorted(exact)]})
    assert len(witnesses) == 2
    return {"normalized_fronts": 128, "tails_mod_sign": 64, "successful": witnesses}


def example(r, p):
    n = r*p
    q = 2*n-1
    assert r < p < 2*r and prime(q)
    a, f, _, _ = turyn(q)
    possible, w, exact = recover(a, a)
    candidates = signed_projections(f, r, p)
    assert set(candidates) == exact == {pair(f)}
    c, d = next(iter(exact))
    assert tuple(direct_correlations(f)) == square_target(a)
    return {"n": n, "r": r, "p": p, "q": q, "H": w,
            "mod16_from_front": len(possible), "exact_from_front": len(exact),
            "projection_trials_from_reference": 8, "integral_unordered": len(candidates),
            "matches_up_to_swap": True, "order": 4*n,
            "gram_pairs": gram_check([a, a, row(c, n), row(d, n)])}


def solve():
    names = ("twin_semiprime.py", "twin_completion.py", "reflection_pair.py",
             "colour_lift.py", "moment_orbits.py")
    return {"source_sha256": {s: sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
                              for s in names},
            "exhaustive_15": exhaustive15(),
            "outside_p_gt_2r": [example(*t) for t in ((7, 13), (11, 17), (31, 37), (29, 41))]}


if __name__ == "__main__":
    assert __debug__
    text = json.dumps(solve(), indent=2)+"\n"
    Path(__file__).with_suffix(".json").write_text(text, encoding="utf-8")
    print(text, end="")
