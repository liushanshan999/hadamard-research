"""Exact checks for the two-prime short-chain bound and its equality cases."""
from hashlib import sha256
from itertools import product
import json
from math import gcd, prod
from pathlib import Path

from reflection_pair import encode, gram_check, recover
from short_chains import join
from twin_completion import divisors, layers, turyn


def odd_shell(x, p, level):
    step = p**(level-1)
    if x % step:
        return 0
    digit = (x//step) % p
    return 0 if not digit else (1 if digit <= p//2 else -1)


def square(row):
    n = len(row)
    assert row[0] == 0 and row[1:] == row[:0:-1] and set(row[1:]) <= {-1, 1}
    return tuple(sum(x*row[(t-i) % n] for i, x in enumerate(row)) for t in range(n))


def normalize(row):
    return tuple(x*row[1] for x in row)


def signed_sums(rows):
    for signs in product((1, -1), repeat=len(rows)-1):
        yield tuple(v[0]+sum(s*x for s, x in zip(signs, v[1:])) for v in zip(*rows))


def ramanujan(d, x):
    return sum(t*mobius(d//t) for t in divisors(gcd(d, x)))


def mobius(m):
    value = 1
    for p in range(3, m+1, 2):
        if m % p:
            continue
        m //= p
        if not m % p:
            return 0
        value = -value
    assert m == 1
    return value


def all_signs(row):
    """Use trace sums instead of compressed classes, then try every spectral sign."""
    n = len(row)
    parts = {}
    for d in divisors(n):
        kernel = tuple(ramanujan(d, x) for x in range(d))
        part = tuple(sum(a*kernel[(t-i) % d] for i, a in enumerate(row))
                     for t in range(d))*(n//d)
        if any(part):
            parts[d] = part
    assert all(sum(v) == n*x for x, v in zip(row, zip(*parts.values())))
    trials = 0
    roots = set()
    for v in signed_sums(list(parts.values())):
        trials += 1
        if all(x % n == 0 for x in v):
            roots.add(normalize(tuple(x//n for x in v)))
    return trials, roots


def crosscheck(row):
    n = len(row)
    w = square(row)
    trials, brute = all_signs(row)
    pieces = {d: [(-1 if i % 2 else 1)*x for x in values]
              for i, (d, values) in enumerate(layers(row).items())}
    blocks, graph = join(n, pieces)
    roots = {normalize(f) for f in signed_sums(blocks)}
    assert brute == roots and graph["count"] == len(roots)
    assert all(square(f) == w for f in roots)
    energy = {d: sum(w[::d]) for d in divisors(n)}
    assert all(sum(sum(row[j::d])**2 for j in range(d)) == v for d, v in energy.items())
    return roots, dict(n=n, sign_trials=trials, graph=graph, energy=energy,
                       failed_compressions=[d for d, v in energy.items() if v > 2*n-d-1],
                       square=list(w), reference="".join("0" if not x else "+" if x > 0 else "-"
                                                         for x in row))


def extremal(p, a, q, b):
    n = p**a*q**b
    axis = tuple(int(t % p**a == 0)-int(t % q**b == 0) for t in range(n))
    blocks = [axis]
    for i in range(1, a+1):
        for j in range(1, b+1):
            h = tuple(odd_shell(t, p, i)*odd_shell(t, q, j) for t in range(n))
            assert [d for d, v in layers(h).items() if any(v)] == [p**i*q**j]
            blocks.append(h)
    row = tuple(map(sum, zip(*blocks)))
    roots, data = crosscheck(row)
    assert roots == {normalize(v) for v in signed_sums(blocks)}
    assert len(roots) == 2**(a*b)
    if (a, b) != (1, 1):
        assert data["failed_compressions"]
    return dict(factors=[p, a, q, b], support=[sum(map(abs, x)) for x in blocks], **data)


def classical():
    a, f, _, _ = turyn(449)
    n = len(a)
    roots, data = crosscheck(tuple(f))
    assert n == 225 and len(roots) == 1 and not data["failed_compressions"]
    candidates, _, exact = recover(a, a)
    assert len(candidates) == 128 and len(exact) == 1
    c, d = [1]+f[1:], [1]+[-x for x in f[1:]]
    assert next(iter(exact)) == tuple(sorted((encode(c), encode(d))))
    assert all(sum(sum(x[i]*x[(i+t) % n] for i in range(n)) for x in (a, a, c, d))
               == 4*n*(t == 0) for t in range(n))
    pairs = gram_check([a, a, c, d])
    assert pairs == 404550
    return dict(q=449, mod16=len(candidates), exact=len(exact), gram_pairs=pairs,
                sums=list(map(sum, (a, a, c, d))), **data)


def many_factors(primes):
    """Factorized audit of the axis term and all single-order tensor supports."""
    k = len(primes)
    assert k % 2 == 0 and k >= 2
    sizes = [p*p for p in primes]
    n = prod(sizes)
    mask = (1 << k)-1
    coeff = [0 if s in (0, mask) else (-1 if s == 1 else 1) for s in range(mask+1)]
    axis_size = sum(prod(m-1 for j, m in enumerate(sizes) if s >> j & 1)
                    for s in range(mask+1) if coeff[s])
    mixed = sum(c*(-1)**s.bit_count() for s, c in enumerate(coeff))
    assert mixed == 0
    orders = {}
    for indices in product((1, 2), repeat=k):
        d = prod(p**i for p, i in zip(primes, indices))
        orders[d] = prod((p-1)*p**(2-i) for p, i in zip(primes, indices))
    assert axis_size + sum(orders.values()) == n-1 and len(orders) == 2**k
    return dict(n=n, primes=primes, axis_size=axis_size, mixed_coefficient=mixed,
                tensor_supports=orders, lower_bound=2**len(orders))


def solve():
    files = ("chain_extrema.py", "short_chains.py", "twin_completion.py", "twin_glue.py",
             "reflection_pair.py", "colour_lift.py", "moment_orbits.py")
    return dict(source_sha256={s: sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
                               for s in files},
                auxiliary=[extremal(3, a, 5, b) for a, b in product((1, 2), repeat=2)],
                turyn=classical(), factorized=many_factors([3, 5, 7, 11]))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    result = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
    for sample in [*result["auxiliary"], result["turyn"]]:
        print(sample["n"], sample["graph"]["count"], sample["failed_compressions"])
    print(result["factorized"])
