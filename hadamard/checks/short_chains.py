"""Signed prime chains in the cyclotomic decomposition of an odd cyclic square."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
import json
from math import gcd, prod
from pathlib import Path

from reflection_pair import direct_correlations, gram_check, prime, recover, row
from twin_completion import divisors, factorization, layers, pair, turyn
from twin_glue import local_numerators, target


def join(n, pieces):
    """Input: verified n times local roots, with arbitrary signs. No reference tail."""
    assert sorted(pieces) == divisors(n)
    edges = {d: [] for d, z in pieces.items() if any(z)}
    sizes = Counter()
    for p, a in factorization(n).items():
        modulus = p**a
        for m in divisors(n//modulus):
            chain = [m*p**j for j in range(a+1)]
            active = [d for d in chain if any(x % modulus for x in pieces[d])]
            sizes[len(active)] += 1
            if len(active) > 3:
                raise ValueError("outside short-chain criterion")
            if not active:
                continue
            # Fix the first sign, then test at most four relative assignments.
            residues = list(zip(*(pieces[d] for d in active)))
            ok = [(1, *s) for s in product((1, -1), repeat=len(active)-1)
                  if all((v[0]+sum(t*x for t, x in zip(s, v[1:]))) % modulus == 0
                         for v in residues)]
            if not ok:
                return None, "incompatible-chain"
            assert len(ok) == 1
            u = active[0]
            for v, sign in zip(active[1:], ok[0][1:]):
                edges[u].append((v, sign))
                edges[v].append((u, sign))

    signed, blocks = {}, []
    for start in edges:
        if start in signed:
            continue
        pending, component = [start], []
        signed[start] = 1
        while pending:
            d = pending.pop()
            component.append(d)
            for e, rel in edges[d]:
                new = signed[d]*rel
                if e not in signed:
                    signed[e] = new
                    pending.append(e)
                elif new != signed[e]:
                    return None, "inconsistent-cycle"
        numerator = [sum(signed[d]*pieces[d][i] for d in component) for i in range(n)]
        assert all(x % n == 0 for x in numerator)
        block = [x//n for x in numerator]
        assert any(block) and block[1:] == block[:0:-1]
        blocks.append((sorted(component), block))

    # These are consequences, not extra constraints on the sign search.
    assert all(sum(abs(b[i]) for _, b in blocks) == (i != 0) for i in range(n))
    data = []
    for ds, b in blocks:
        classes = {gcd(i, n) for i, x in enumerate(b) if x}
        assert all(bool(x) == (gcd(i, n) in classes) for i, x in enumerate(b))
        data.append({"orders": ds, "support_gcd": sorted(classes)})
    return [b for _, b in blocks], {"chain_sizes": sorted(sizes.items()),
                                      "components": data, "count": 2**(len(blocks)-1)}


def expand(blocks, w):
    out = set()
    for signs in product((1, -1), repeat=len(blocks)-1):
        f = [v[0]+sum(t*x for t, x in zip(signs, v[1:])) for v in zip(*blocks)]
        assert direct_correlations(f) == list(w)
        out.add(pair(f))
    assert len(out) == 2**(len(blocks)-1)
    return out


def from_target(w, *, front=False):
    n = len(w)
    assert n > 1 and n % 2 and w[0] == n-1 and w[1:] == w[:0:-1]
    assert all(z % 2 for z in w[1:])
    parts, ell, _ = local_numerators(w, from_front=front)
    if parts is None:
        return set(), "local-rejection"
    blocks, data = join(n, parts)
    if blocks is None:
        return set(), data
    data["split_prime"] = ell
    return expand(blocks, w), data


def exhaustive(n):
    table = defaultdict(set)
    for bits in range(1 << (n//2-1)):
        f = [0]+row(bits, n)[1:]
        table[tuple(direct_correlations(f))].add(pair(f))
    sizes = Counter()
    for w, expected in table.items():
        actual, data = from_target(w)
        assert actual == expected
        sizes[data["count"]] += 1
    # Also check unattainable targets over a bounded coefficient box.
    outcomes = Counter()
    if n <= 9:
        for half in product(range(2-n, n, 2), repeat=n//2):
            w = (n-1, *half, *half[::-1])
            actual, data = from_target(w)
            assert actual == table.get(w, set())
            outcomes["accepted" if actual else data] += 1
    return {"n": n, "tail_directions": 1 << (n//2-1), "distinct_squares": len(table),
            "sizes": sorted(sizes.items()), "full_odd_box_through_n9": dict(outcomes)}


def classical(q, extract):
    a, f, _, _ = turyn(q)
    n, w = len(a), target(a)
    if extract:
        exact, data = from_target(w, front=True)
    else:
        parts = {d: [(-1 if i % 2 else 1)*x for x in z]
                 for i, (d, z) in enumerate(layers(f).items())}
        blocks, data = join(n, parts)
        exact = expand(blocks, w)
    possible, _, other = recover(a, a)
    assert exact == other and pair(f) in exact
    return dict(q=q, n=n, from_front_only=extract, mod16=len(possible),
                gram_pairs=[gram_check([a, a, row(i, n), row(j, n)])
                            for i, j in sorted(exact)], **data)


def shells(primes):
    n = prod(primes)
    assert all(prime(p) and p % 4 == 1 for p in primes)
    f, step = [0]*n, 1
    for p in primes:
        squares = {x*x % p for x in range(1, p)}
        for i in range(step, n, step):
            digit = (i//step) % p
            if digit:
                assert f[i] == 0
                f[i] = 1 if digit in squares else -1
        step *= p
    assert not sum(f) and f[1:] == f[:0:-1]
    parts = layers(f)
    blocks, data = join(n, parts)
    w = direct_correlations(f)
    actual = expand(blocks, w)
    assert len(actual) >= 2**(len(primes)-1)
    # Exhaust all rational sign choices independently of the edges.
    terms = [v for v in parts.values() if any(v)]
    brute = set()
    for signs in product((1, -1), repeat=len(terms)-1):
        numer = [v[0]+sum(s*x for s, x in zip(signs, v[1:])) for v in zip(*terms)]
        if all(x % n == 0 for x in numer):
            brute.add(pair([x//n for x in numer]))
    assert actual == brute
    return dict(n=n, factors=primes, all_order_sign_trials=2**(len(terms)-1), **data)


def solve():
    names = ("short_chains.py", "twin_glue.py", "twin_completion.py", "reflection_pair.py",
             "colour_lift.py", "moment_orbits.py")
    return {"source_sha256": {s: sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
                              for s in names},
            "target_only": [exhaustive(n) for n in range(3, 26, 2)],
            "classical": [classical(q, q <= 149) for q in (29, 89, 125, 149, 389, 449)],
            "auxiliary_only": [shells(ps) for ps in ([5, 5], [5, 13], [5, 5, 13], [5, 13, 17])]}


if __name__ == "__main__":
    assert __debug__
    data = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8")
    print("distinct squares", sum(x["distinct_squares"] for x in data["target_only"]))
    for x in data["classical"]+data["auxiliary_only"]:
        print(x["n"], x["count"], x["components"])
