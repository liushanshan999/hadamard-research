"""Compare doubling-orbit, binary elimination and integral cyclotomic completions."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
import json
from math import isqrt
from pathlib import Path
from random import Random

from reflection_pair import (direct_correlations, doubling, encode, gram_check,
                             prime, recover, row)


def base_field(q):
    if prime(q):
        return (lambda x, y: (x+y) % q), (lambda x, y: x*y % q)
    if q == 49:
        # F_7[t]/(t^2+1).
        def add7(x, y):
            return (x+y) % 7 + 7*((x//7+y//7) % 7)

        def mul7(x, y):
            a, b, c, d = x % 7, x//7, y % 7, y//7
            return (a*c-b*d) % 7 + 7*((a*d+b*c) % 7)

        return add7, mul7
    assert q == 125
    # F_5[t]/(t^3+t+1). Encode the three coefficients in base 5.
    assert all((x**3+x+1) % 5 for x in range(5))
    triples = [(i % 5, i//5 % 5, i//25) for i in range(q)]

    def pack(a, b, c):
        return a % 5 + 5*(b % 5) + 25*(c % 5)

    def add(x, y):
        a, b, c = triples[x]
        d, e, f = triples[y]
        return pack(a+d, b+e, c+f)

    def mul(x, y):
        a, b, c = triples[x]
        d, e, f = triples[y]
        third, fourth = b*f+c*e, c*f
        return pack(a*d-third, a*e+b*d-third-fourth, a*f+b*e+c*d-fourth)

    return add, mul


def turyn(q):
    assert q % 4 == 1
    add, mul = base_field(q)
    n = (q+1)//2
    squares = {mul(x, x) for x in range(1, q)}
    assert len(squares) == (q-1)//2 and 0 not in squares
    d = next(x for x in range(1, q) if x not in squares)

    def chi(x):
        return 0 if not x else (1 if x in squares else -1)

    def times(x, y):
        a, b = x
        u, v = y
        return add(mul(a, u), mul(d, mul(b, v))), add(mul(a, v), mul(b, u))

    def power(x, e):
        acc = (1, 0)
        while e:
            if e % 2:
                acc = times(acc, x)
            x = times(x, x)
            e //= 2
        return acc

    primes = [p for p in range(2, n+1) if n % p == 0 and prime(p)]
    for v in range(q):
        g = power((v, 1), 2*(q-1))
        if all(power(g, n//p) != (1, 0) for p in primes):
            break
    assert power(g, n) == (1, 0) and all(power(g, n//p) != (1, 0) for p in primes)
    p_row, f = [], []
    x = (1, 0)
    for _ in range(n):
        a, b = x
        assert mul(a, a) == add(1, mul(d, mul(b, b)))
        p_row.append(chi(a))
        f.append(chi(b))
        x = times(x, g)
    assert f[0] == 0 and all(abs(t) == 1 for t in f[1:])
    assert p_row[0] == 1 and all(abs(t) == 1 for t in p_row)
    assert f[1:] == f[:0:-1] and p_row[1:] == p_row[:0:-1]
    return p_row, f, d, g


def factorization(n):
    out = {}
    p = 3
    while n > 1:
        if n % p:
            p += 2
            continue
        n //= p
        out[p] = out.get(p, 0) + 1
    return out


def projection(f, m):
    return tuple(sum(f[i::m]) for i in range(m))


def divisors(n):
    return [d for d in range(1, n+1, 2) if n % d == 0]


def layers(f):
    """n times each rational frequency projector, via divisor subtraction."""
    n = len(f)
    pieces = {}
    for d in divisors(n):
        sums = projection(f, d)
        piece = [d*sums[i % d] for i in range(n)]
        for e, lower in pieces.items():
            if d % e == 0:
                piece = [x-y for x, y in zip(piece, lower)]
        pieces[d] = piece
    assert list(map(sum, zip(*pieces.values()))) == [n*x for x in f]
    return pieces


def graph(w):
    """Read only the target W. A nonzero reduction locks an entire p-chain."""
    n = len(w)
    parts = layers(w)
    groups = [{d} for d, v in parts.items() if any(v)]
    assert len(groups) == len(parts) - (sum(w) == 0)
    for p, a in factorization(n).items():
        for m in parts:
            if m % p == 0 or not any(x % p for x in parts[m][:m]):
                continue
            chain = {m*p**j for j in range(a+1)}
            hit = [g for g in groups if g & chain]
            joined = set().union(*hit)
            assert chain <= joined
            groups = [g for g in groups if not g & chain] + [joined]
    return sorted(sorted(g) for g in groups)


def short_chain_graph(f):
    """Use the actual denominator p^a, not just reduction of W modulo p."""
    n = len(f)
    parts = layers(f)
    groups = [{d} for d, v in parts.items() if any(v)]
    complete = True
    for p, a in factorization(n).items():
        modulus = p**a
        for m in divisors(n//modulus):
            chain = [m*p**j for j in range(a+1)]
            active = {d for d in chain if any(x % modulus for x in parts[d])}
            assert all(sum(v) % modulus == 0 for v in zip(*(parts[d] for d in chain)))
            assert len(active) != 1
            if len(active) > 3:
                complete = False
            elif active:
                joined = set().union(*(g for g in groups if g & active))
                groups = [g for g in groups if not g & active] + [joined]
    return sorted(sorted(g) for g in groups), complete


def pair(f):
    x = encode([1]+f[1:])
    return tuple(sorted((x, x ^ ((1 << (len(f)//2))-1))))


def integral_fiber(f, groups):
    """All integral square roots up to sign, given one symmetric root."""
    n = len(f)
    parts = layers(f)
    assert {d for d, v in parts.items() if any(v)} == {d for g in groups for d in g}
    totals = [list(map(sum, zip(*(parts[d] for d in g)))) for g in groups]
    out = set()
    for bits in product((1, -1), repeat=len(groups)-1):
        signs = (1,) + bits
        z = [sum(a*b for a, b in zip(signs, v)) for v in zip(*totals)]
        if any(x % n for x in z):
            continue
        root = [x//n for x in z]
        assert root[0] == 0 and all(abs(x) == 1 for x in root[1:])
        assert pair(root) not in out
        out.add(pair(root))
    if all(a == 1 for a in factorization(n).values()):
        assert len(out) == 2**(len(groups)-1)
    return out


def exhaustive(n):
    # Every attainable target F^2, even if it has no realizing front pair.
    by_square = defaultdict(set)
    for i in range(1 << (n//2-1)):
        f = [0]+row(i, n)[1:]
        by_square[tuple(direct_correlations(f))].add(pair(f))
    sizes = Counter()
    strict = power_checks = 0
    for w, expected in by_square.items():
        code = min(expected)[0]
        f = [0]+row(code, n)[1:]
        groups = graph(w)
        actual = integral_fiber(f, groups)
        assert expected == actual
        refined, complete = short_chain_graph(f)
        assert complete and len(actual) == 2**(len(refined)-1)
        assert integral_fiber(f, refined) == expected
        factors = factorization(n)
        if len(factors) == 1 and sum(f) % next(iter(factors)):
            assert power_root(w) == {next(iter(expected))} == expected
            power_checks += 1
        sizes[len(actual)] += 1
        strict += len(actual) < 2**(len(groups)-1)
    return {"n": n, "targets": len(by_square), "unordered_roots": sum(map(len, by_square.values())),
            "exact_size_histogram": sorted(sizes.items()), "strict_graph_bounds": strict,
            "short_chain_exact_sets_verified": len(by_square), "nonzero_power_tests": power_checks}


def mod_product(a, b, p):
    """Cyclic product via integer packing; leave enough bits to prevent carries."""
    n = len(a)
    width = (n*(p-1)**2).bit_length()
    mask = (1 << width)-1

    def pack(x):
        return sum((t % p) << (i*width) for i, t in enumerate(x))

    z = pack(a)*pack(b)
    return [(((z >> (i*width)) & mask) + ((z >> ((i+n)*width)) & mask)) % p
            for i in range(n)]


def power_root(w):
    """Input W alone. Use only when W(1) is a nonzero square modulo p."""
    n = len(w)
    factors = factorization(n)
    assert len(factors) == 1
    p = next(iter(factors))
    t = isqrt(sum(w))
    assert t*t == sum(w) and t % p
    exp = (n+1)//2
    base, result = list(w), [pow(t, -1, p)]+[0]*(n-1)
    while exp:
        if exp % 2:
            result = mod_product(result, base, p)
        exp //= 2
        if exp:
            base = mod_product(base, base, p)
    assert mod_product(result, result, p) == [x % p for x in w]
    if result[0] or any(x not in (1, p-1) for x in result[1:]):
        return set()
    f = [0]+[1 if x == 1 else -1 for x in result[1:]]
    if direct_correlations(f) != list(w):
        assert n != p
        return set()
    return {pair(f)}


def order_3452():
    n = 863
    sums = {(a, b): t for t in range(2, isqrt(2*n-1)+1, 4)
            for a in range(1, isqrt(4*n)+1, 2) for b in range(a, isqrt(4*n)+1, 2)
            if a*a+b*b+2*t*t == 4*n-2}
    assert len(sums) == 10
    rng = Random(n)
    mask = (1 << n)-1
    seen = {}

    def rotate(x, j):
        return ((x << j) & mask) | (x >> (n-j))

    # Negative supports are (1+X+X^3)D and (1+X^2+X^3)D modulo two.
    for trial in range(1, 1001):
        seed = rng.getrandbits(n)
        bits = [seed ^ rotate(seed, j) ^ rotate(seed, 3) for j in (1, 2)]
        key = tuple(sorted(abs(n-2*x.bit_count()) for x in bits))
        if key not in sums or key in seen:
            continue
        a, b = [[1-2*((x >> i) & 1) for i in range(n)] for x in bits]
        s = [x+y for x, y in zip(direct_correlations(a), direct_correlations(b))]
        assert all((x-2*n) % 8 == 0 for x in s[1:])
        w = [n-1]+[-x//2 for x in s[1:]]
        assert sum(w) == sums[key]**2
        candidates, _, exact = recover(a, b)
        assert len(candidates) == 1 and power_root(w) == exact == set()
        seen[key] = {"abs_sums": [*key, sums[key]], "trial": trial,
                     "D_hex": hex(seed), "mod16": len(candidates), "exact": len(exact)}
        if len(seen) == len(sums):
            break
    assert seen.keys() == sums.keys()
    # Positive auxiliary target, not a claimed front pair or Hadamard matrix.
    f = [0]+[1]*216+[-1]*215
    f += f[:0:-1]
    assert len(f) == n and sum(f) == 2
    assert power_root(direct_correlations(f)) == {pair(f)}
    return {"auxiliary_only_F_sum_2_recovered": True, "random_seed": n,
            "one_front_example_per_sum_triple": [seen[k] for k in sorted(seen)]}


def check(q):
    p_row, f, d, g = turyn(q)
    n = len(f)
    c, e = [1]+f[1:], [1]+[-x for x in f[1:]]
    w_target = [q-x if i == 0 else -x for i, x in enumerate(direct_correlations(p_row))]
    assert direct_correlations(f) == w_target
    factors = factorization(n)
    tau = 1
    for v in factors.values():
        tau *= v+1
    locked = {p: v for p, v in factors.items() if p % 4 == 3}
    assert all(sum(f) % p for p in locked)
    h = len(doubling(n))
    candidates, w, exact = recover(p_row, p_row)
    assert w == h and h >= tau-1
    assert tuple(sorted((encode(c), encode(e)))) in exact
    assert len(candidates) == 2**(h-1)
    bound = 2**(tau-1-sum(locked.values()))
    groups = graph(w_target)
    graph_bound = 2**(len(groups)-1)
    assert len(exact) <= graph_bound <= bound
    assert integral_fiber(f, groups) == exact
    refined, complete = short_chain_graph(f)
    assert integral_fiber(f, refined) == exact
    if complete:
        assert len(exact) == 2**(len(refined)-1)
    power_checked = len(factors) == 1 and sum(f) % next(iter(factors)) != 0
    if power_checked:
        assert power_root(w_target) == exact
    for u, v in exact:
        x, y = row(u, n), row(v, n)
        assert x[1:] == [-a for a in y[1:]]
        tail = [0]+x[1:]
        sign = 1 if sum(tail) == sum(f) else -1
        assert sum(tail) == sign * sum(f)
        for p, a in locked.items():
            assert projection(tail, p**a) == projection([sign*z for z in f], p**a)

    # Use the time-domain description of the same mod-16 candidates, without
    # constructing the matrix of the linear system. Factor out the global swap.
    orbits = doubling(n)
    check_pairs = set()
    for flips in product((1, -1), repeat=h-1):
        other = f.copy()
        for orbit, sign in zip(orbits[1:], flips):
            for j in orbit:
                other[j] = other[-j] = sign*f[j]
        check_pairs.add(pair(other))
    assert check_pairs == candidates
    words = ["".join("1" if t > 0 else "-" for t in x) for x in (p_row, p_row, c, e)]
    record = {
        "q": q, "n": n, "order": 4*n, "n_factors": factors, "nonsquare": d,
        "generator": g, "P_sum": sum(p_row), "F_sum": sum(f), "tau": tau,
        "H": h, "L": sum(locked.values()), "mod16_pairs": len(candidates),
        "prime_power_bound": bound, "graph_components": groups,
        "graph_upper_bound": graph_bound, "exact_pairs": len(exact),
        "short_chain_groups": refined, "all_chains_short": complete,
        "nonzero_power_test": power_checked,
        "direct_P_F_identity": True, "independent_orbit_sets_match": True,
        "integral_projectors_match_exact_set": True,
        "canonical_rows_sha256": sha256(("\n".join(words)+"\n").encode("ascii")).hexdigest(),
    }
    if n == 9:
        stronger = {i for i, j in candidates
                    if all((x-y) % 16 == 0 for x, y in
                           zip(direct_correlations([0]+row(i, n)[1:]), w_target))}
        assert len(stronger) == 1 and len(candidates) == 2
        record["stronger_F_squared_mod16"] = len(stronger)
    if n == 15:
        assert len(exact) == 2
        record["P"] = words[0]
        record["roots_modulo_sign"] = ["0"+"".join("+" if a > 0 else "-" for a in row(i, n)[1:])
                                      for i, j in sorted(exact)]
        record["all_gram_checks"] = [
            gram_check([p_row, p_row, row(i, n), row(j, n)]) for i, j in sorted(exact)]
    if n <= 135:
        record["gram_off_diagonal_pairs"] = gram_check([p_row, p_row, c, e])
    return record


def solve():
    return {"source_sha256": {s: sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
                              for s in ("twin_completion.py", "reflection_pair.py",
                                        "colour_lift.py", "moment_orbits.py")},
            "exhaustive_auxiliary_fibers": [exhaustive(n) for n in range(3, 26, 2)],
            "classical_inputs": [check(q) for q in (5, 17, 29, 41, 49, 53, 125, 269, 809, 4373)],
            "order_3452": order_3452()}


if __name__ == "__main__":
    assert __debug__
    data = json.dumps(solve(), ensure_ascii=False, indent=2) + "\n"
    Path(__file__).with_suffix(".json").write_text(data, encoding="utf-8")
    print(data, end="")
