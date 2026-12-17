"""Recover the unique twin tail from a symmetric front A alone, n=p^a odd."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

from reflection_pair import direct_correlations, gram_check, recover, row
from twin_completion import factorization, mod_product, pair, projection, turyn


def primitive(values, p, d):
    """Power-basis coordinates modulo Phi_d, d=p^j."""
    h = d//p
    folded = projection(values, d)
    return [x-folded[d-h+i % h] for i, x in enumerate(folded[:d-h])]


def unit_part(z, p, d):
    """Divide exactly by pi=1-X, with residue map X -> 1 mod p."""
    assert any(z)
    h = d//p
    v = 0
    while sum(z) % p == 0:
        multiple = sum(z)//p
        acc = 0
        for i, x in enumerate(z):
            acc += x - (multiple if i % h == 0 else 0)
            z[i] = acc
        assert acc == multiple
        v += 1
    return v, z


def local_root(w, p, d):
    """Return one candidate up to sign, or reject. The caller checks exactness."""
    repeat = len(w)//d
    target = primitive(w, p, d)
    if not any(target):
        return None, None
    valuation, unit = unit_part(target, p, d)
    if valuation % 2:
        return None, valuation
    residue = sum(unit) % p
    start = next((x for x in range(1, p) if (x*x*residue-1) % p == 0), None)
    if start is None:
        return None, valuation
    modulus = p
    exponent = 1
    while modulus <= 4*repeat:
        modulus *= p
        exponent += 1
    e = len(unit)
    pad = [0]*(d-e)

    def multiply(x, y):
        z = mod_product(x+pad, y+pad, modulus)
        return [a % modulus for a in primitive(z, p, d)]

    # One Newton step doubles the number of correct pi-adic digits.
    inv = [start]+[0]*(e-1)
    precision = 1
    half = (modulus+1)//2
    while precision < e*exponent:
        error = multiply(unit, multiply(inv, inv))
        factor = [((3*(i == 0)-x)*half) % modulus for i, x in enumerate(error)]
        inv = multiply(inv, factor)
        precision *= 2
    y = multiply(unit, inv)
    k = valuation//2
    pi = [1, modulus-1] + [0]*(e-2)
    while k:
        if k % 2:
            y = multiply(y, pi)
        k //= 2
        if k:
            pi = multiply(pi, pi)
    out = [x if x <= modulus//2 else x-modulus for x in y]
    if max(map(abs, out)) > 2*repeat:
        return None, valuation
    return out, valuation


def from_front(a):
    """Only the front is supplied. There is no seed root or mod-16 candidate."""
    n = len(a)
    assert n > 1 and n % 2 and a[1:] == a[:0:-1] and set(a) <= {-1, 1}
    factors = factorization(n)
    assert len(factors) == 1
    p = next(iter(factors))
    w = [-x for x in direct_correlations(a)]
    w[0] += 2*n-1
    s = sum(w)
    trace = []
    if s < 0 or isqrt(s)**2 != s:
        return set(), trace, "augmentation"
    d = n
    b = [0]*n
    while d > 1:
        repeat = n//d
        z, valuation = local_root(w, p, d)
        step = {"d": d, "P": repeat, "pi_valuation_W": valuation}
        trace.append(step)
        if z is None:
            return set(), trace, "local-root"
        old = primitive(b, p, d)
        if repeat > 1 and all(x % repeat == 0 for x in z):
            return set(), trace, "forbidden-divisibility"
        options = [sign for sign in ((1,) if d == n else (1, -1))
                   if all((sign*x-y) % repeat == 0 for x, y in zip(z, old))]
        if not options:
            return set(), trace, "incompatible"
        assert len(options) == 1
        sign = step["sign"] = options[0]
        step["nonzero_residue"] = next((i for i, x in enumerate(z) if x % repeat), None)
        # Product of the already processed factors: 1+X^d+...+X^(n-d).
        diff = [(sign*x-y)//repeat for x, y in zip(z, old)]
        for offset in range(0, n, d):
            for i, x in enumerate(diff):
                b[offset+i] += x
        assert primitive(b, p, d) == [sign*x for x in z]
        d //= p
    # Adding a constant word is the only freedom left. F(0)=0 fixes it.
    f = [x-b[0] for x in b]
    if (any(abs(x) != 1 for x in f[1:]) or f[1:] != f[:0:-1] or
            direct_correlations(f) != w):
        return set(), trace, "exact-check"
    return {pair(f)}, trace, "accepted"


def exhaustive(n):
    # Direct lookup of every possible tail, including targets not met by A.
    table = defaultdict(set)
    for bits in range(1 << (n//2-1)):
        f = [0]+row(bits, n)[1:]
        table[tuple(direct_correlations(f))].add(pair(f))
    counts = Counter()
    for bits in range(1 << (n//2)):
        a = row(bits, n)
        w = [-x for x in direct_correlations(a)]
        w[0] += 2*n-1
        expected = table.get(tuple(w), set())
        actual, _, status = from_front(a)
        assert expected == actual and len(expected) <= 1
        counts[status] += 1
    return {"n": n, "fronts": sum(counts.values()), "outcomes": dict(counts),
            "ambiguous_auxiliary_targets": sum(len(x) > 1 for x in table.values())}


def witness(q):
    a, reference, _, _ = turyn(q)
    n = len(a)
    result, steps, status = from_front(a)
    assert status == "accepted" and result == {pair(reference)}
    candidates, _, exact = recover(a, a)
    assert result == exact
    i, j = next(iter(result))
    c, d = row(i, n), row(j, n)
    assert c[1:] == [-v for v in d[1:]]
    gram = gram_check([a, a, c, d]) if n <= 135 else None
    return {"q": q, "n": n, "F_sum_abs": abs(sum(reference)),
            "mod16": len(candidates), "exact": len(result), "steps": steps,
            "ordered_gram_row_pairs_i_lt_j": gram, "matched_Turyn_up_to_swap": True}


def solve():
    cases = [exhaustive(n) for n in (3, 5, 7, 9, 11, 13, 17, 19, 23, 25, 27)]
    examples = [witness(q) for q in (5, 17, 49, 53, 4373)]
    assert examples[2]["F_sum_abs"] == 0
    assert any(step["pi_valuation_W"] > 0 for step in examples[2]["steps"])
    return {"source_sha256": {name: sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                              for name in ("prime_rigidity.py", "twin_completion.py",
                                           "reflection_pair.py", "colour_lift.py", "moment_orbits.py")},
            "exhaustive": cases, "known_inputs": examples,
            "all_fronts": sum(x["fronts"] for x in cases),
            "successful_fronts": sum(x["outcomes"].get("accepted", 0) for x in cases)}


if __name__ == "__main__":
    assert __debug__
    data = json.dumps(solve(), ensure_ascii=False, indent=2)+"\n"
    Path(__file__).with_suffix(".json").write_text(data, encoding="utf-8")
    print(data, end="")
