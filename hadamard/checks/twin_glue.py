"""Check sign alignment without binary elimination or the rank-one ansatz.

Small inputs use elementary split-prime DFTs to find local roots from A alone.
This test extractor enumerates signs *inside* each component, unlike the
number-field factoring algorithm in the proof. Larger tests only check gluing.
"""
from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt
from pathlib import Path

from reflection_pair import direct_correlations, doubling, gram_check, prime, row
from twin_completion import divisors, factorization, layers, turyn


def target(a):
    return [(2*len(a)-1)*(i == 0)-x for i, x in enumerate(direct_correlations(a))]


def centered(x, modulus):
    return (x+modulus//2) % modulus-modulus//2


def local_numerators(w, *, from_front=True):
    """Find n E_d F up to sign. Use the tighter spectral bound only for fronts."""
    n = len(w)
    ell = 1+2*n*(100*n+1)
    while not prime(ell):
        ell += 4*n
    assert ell % 4 == 3 and ell > 2*n*n
    g = next(root for a in range(2, ell)
             if all(pow(root := pow(a, (ell-1)//n, ell), n//p, ell) != 1
                    for p in factorization(n)))
    assert pow(g, n, ell) == 1
    powers = [pow(g, i, ell) for i in range(n)]
    pieces, trace = {}, {}
    wn = layers(w)
    for d in divisors(n):
        # Pair the frequencies j,-j; all inverse DFT entries are unnormalized.
        js = [j for j in range(n//2+1) if n//gcd(n, j) == d]
        terms = []
        for j in js:
            value = sum(x*powers[j*i % n] for i, x in enumerate(w)) % ell
            root = pow(value, (ell+1)//4, ell)
            if root*root % ell != value:
                return None, ell, trace
            if root:
                terms.append([root*(powers[j*i % n] + (j != 0)*powers[-j*i % n]) % ell
                              for i in range(d)])
        spectral_bound = isqrt(2*n)+1 if from_front else n-1
        bound = min(n*n, (1 if d == 1 else 2*len(js))*spectral_bound)
        tests, survivors = 0, 0
        if not terms:
            if any(wn[d]):
                return None, ell, trace
            pieces[d] = [0]*n
            continue
        current = list(map(sum, zip(*terms)))
        for step in range(1 << (len(terms)-1)):
            if step:
                k = (step & -step).bit_length()-1
                direction = -2 if (step >> (k+1)) % 2 == 0 else 2
                current[0] += direction*terms[k][0]
            tests += 1
            if abs(centered(current[0], ell)) > bound:
                continue
            survivors += 1
            gray = step ^ (step >> 1)
            signs = [-1 if gray >> k & 1 else 1 for k in range(len(terms))]
            block = [centered(sum(s*x for s, x in zip(signs, xs)), ell) for xs in zip(*terms)]
            assert block[0] == centered(current[0], ell)
            if max(map(abs, block)) > bound:
                continue
            z = block*(n//d)
            if layers(z)[d] != [n*x for x in z]:
                continue
            if direct_correlations(z) == [n*x for x in wn[d]]:
                pieces[d] = z
                break
        else:
            return None, ell, trace
        trace[d] = {"local_sign_trials": tests, "first_coordinate_survivors": survivors}
    return pieces, ell, trace


def glue(w, roots, p):
    n = len(w)
    m = n//p
    assert prime(p) and n == m*p and n % 2 and p > 2*m
    outside = [i for i in range(n) if i % p]
    groups, paired = {}, {}
    for d in divisors(m):
        u, v = roots[d], roots[d*p]
        ok = [s for s in (1, -1) if all((x+s*y) % p == 0 for x, y in zip(u, v))]
        if not ok or (len(ok) > 1 and any(u)):
            return None, {}
        paired[d] = ok[0]
        groups[d] = [x+ok[0]*y for x, y in zip(u, v)]

    def off_projection(d, i):
        # m times the order-d projector in the C_m coordinate of one slice.
        return sum(c*sum(off[(i+k*p) % n] for k in range(0, m, c))*mobius(d//c)
                   for c in divisors(d))

    off = {}
    for i in outside:
        value = centered(sum(g[i] for g in groups.values())*pow(n, -1, 4), 4)
        if abs(value) != 1:
            return None, {}
        off[i] = value
    oriented = {1: 1}
    witnesses = {}
    for d in divisors(m):
        if d == 1:
            continue
        k = next((i for i in outside if groups[d][i]), None)
        if k is None:
            return None, {}
        t = p*off_projection(d, k)
        if abs(t) != abs(groups[d][k]):
            return None, {}
        oriented[d] = t//groups[d][k]
        witnesses[d] = k
    total = [sum(oriented[d]*groups[d][i] for d in groups) for i in range(n)]
    if any(x % n for x in total):
        return None, {}
    f = [x//n for x in total]
    if (f[0] or any(abs(x) != 1 for x in f[1:]) or f[1:] != f[:0:-1] or
            any(f[i] != off[i] for i in outside) or direct_correlations(f) != w):
        return None, {}
    return f, {"pair_signs": paired, "slice_signs": oriented, "nonzero_positions": witnesses}


def mobius(t):
    factors = factorization(t)
    return 0 if any(k > 1 for k in factors.values()) else (-1)**len(factors)


def example(q, extract):
    a, reference, _, _ = turyn(q)
    n = len(a)
    w, p = target(a), max(factorization(n))
    record = {"q": q, "n": n, "p": p, "H": len(doubling(n)), "from_A_alone": extract}
    if extract:
        roots, ell, trace = local_numerators(w)
        assert roots is not None
        record.update(auxiliary_prime=ell, local_extraction=trace)
    else:
        roots = layers(reference)
    f, details = glue(w, roots, p)
    assert f == reference or f == [-x for x in reference]
    record.update(details)
    if extract:
        record["gram_pairs"] = gram_check([a, a, [1]+f[1:], [1]+[-x for x in f[1:]]])
    trials = 0
    for signs in product((1, -1), repeat=len(roots)):
        supplied = {d: [s*x for x in roots[d]] for s, d in zip(signs, roots)}
        actual, _ = glue(w, supplied, p)
        assert actual == f or actual == [-x for x in f]
        trials += 1
    record["all_local_sign_vectors"] = trials
    return record


def exhaustive21():
    # No field or orbit arguments: build a complete dictionary of integer squares.
    n = 21
    table = {}
    for bits in range(1 << (n//2-1)):
        f = [0]+row(bits, n)[1:]
        table.setdefault(tuple(direct_correlations(f)), []).append(f)
    good = 0
    for bits in range(1 << (n//2)):
        w = target(row(bits, n))
        expected = table.get(tuple(w), [])
        assert len(expected) <= 1
        roots, _, _ = local_numerators(w)
        actual = None if roots is None else glue(w, roots, 7)[0]
        assert (actual is not None) == bool(expected)
        if actual is not None:
            assert actual == expected[0] or actual == [-x for x in expected[0]]
            good += 1
    return {"normalized_fronts": 1 << (n//2), "successful": good,
            "ambiguous_without_front": sum(len(x) > 1 for x in table.values())}


def solve():
    return {"source_sha256": {name: sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                              for name in ("twin_glue.py", "twin_completion.py", "reflection_pair.py",
                                           "colour_lift.py", "moment_orbits.py")},
            "exhaustive_n21": exhaustive21(),
            "known_inputs": [example(q, q < 200) for q in (41, 101, 109, 521, 761, 929)]}


if __name__ == "__main__":
    assert __debug__
    data = json.dumps(solve(), ensure_ascii=False, indent=2)+"\n"
    Path(__file__).with_suffix(".json").write_text(data, encoding="utf-8")
    print(data, end="")
