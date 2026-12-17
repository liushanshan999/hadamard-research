"""Exact conditional moments of the fourth convolution at the origin."""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb, isqrt
from pathlib import Path


def canonical(x, p):
    a = x % p
    return min(a, p-a)


def intersections(p):
    assert p > 7 and all(p % j for j in range(2, isqrt(p)+1))
    m = p//2
    edges = {tuple(sorted((i, canonical(3*i, p)))) for i in range(1, m+1)}
    assert len(edges) == m
    anchored = {j for i, j in edges if i == 1}
    assert len(anchored) == 2
    # Incidences of {1,j} and {1,j,k} in all quartets containing 1.
    pairs, triples = Counter(), Counter()
    through_one = 0
    for j, k in combinations(range(2, m+1), 2):
        ends = {canonical(1+b+c, p) for b in (j, -j) for c in (k, -k)}
        for last in ends:
            if last <= k:
                continue
            through_one += 1
            pairs.update((j, k, last))
            triples.update(((j, k), (j, last), (k, last)))
    size = m*(m-2)*(m-3)//6
    assert 4*size == m*through_one
    assert sum(pairs.values()) == sum(triples.values()) == 3*through_one

    def anchored_sum(s, value):
        assert m*value % s == 0
        return m*value//s

    degrees = {
        "22": [m*m, m*2**2, m],
        "24": [m*size, m*2*through_one, anchored_sum(2, sum(pairs[j] for j in anchored))],
        "44": [size*size, m*through_one**2,
               anchored_sum(2, sum(x*x for x in pairs.values())),
               anchored_sum(3, sum(x*x for x in triples.values())), size],
    }
    counts = {}
    for key, sums in degrees.items():
        counts[key] = [sum((-1)**(s-j)*comb(s, j)*sums[s] for s in range(j, len(sums)))
                       for j in range(len(sums))]
        assert min(counts[key]) >= 0 and sum(counts[key]) == sums[0]
    return dict(edges=m, quartets=size, through_one=through_one,
                incidence_sums=degrees, exact_intersections=counts)


def moments(p, r, data):
    m = p//2
    e = {s: Fraction(sum((-1)**j*comb(r, j)*comb(m-r, s-j) for j in range(s+1)),
                     comb(m, s)) for s in range(0, min(m, 8)+1, 2)}
    c = 3*(p-1)*(p-2)+24*((m-2*r)**2-m)
    linear = -16*data["edges"]*e[2]+48*data["quartets"]*e[4]
    second = 0
    for key, scale in (("22", 16**2), ("24", -2*16*48), ("44", 48**2)):
        a, b = map(int, key)
        second += scale*sum(count*e[a+b-2*j] for j, count in
                            enumerate(data["exact_intersections"][key]) if count)
    variance = second-linear**2
    assert variance >= 0
    return c+linear, variance


def front_lower_bound(p, alpha, t):
    # After orienting the two sums positively, each coordinate is fixed mod 4.
    k = (p-alpha)//2
    two = p-k if (t-2*k) % 4 == 2 else k
    return max(4*two, 4*alpha*t-4*two)


def residue64(p, t):
    total = ((p-1)**2-t*t)//8
    return ((p-1)**2+(p-1)*(p-2)**2-16*(p-4)*total) % 64


def limits(p, t, fronts):
    basic = (2*p-1)*(p-1)
    loss = min(sum(front_lower_bound(p, a, t) for a in pair)//2 for pair in fronts)
    tightened = basic-loss
    return basic, tightened-(tightened-residue64(p, t)) % 64


def one_sided(mu, var, bound):
    if mu <= bound:
        return Fraction(1)
    return var/(var+(mu-bound)**2)


def exhaustive(p):
    """Direct integer autocorrelations for every signed tail, including negations."""
    m, data = p//2, intersections(p)
    buckets = defaultdict(list)
    for bits in product((1, -1), repeat=m):
        f = (0, *bits, *bits[::-1])
        z = sum(sum(x*f[(j+d) % p] for j, x in enumerate(f))**2 for d in range(p))
        buckets[bits.count(-1)].append(z)
        t = abs(sum(f))
        assert z % 64 == residue64(p, t)
    for r, values in buckets.items():
        mu, var = moments(p, r, data)
        assert len(values) == comb(m, r) and sum(values) == mu*len(values)
        assert sum(z*z for z in values) == (var+mu**2)*len(values)
        bound = (2*p-1)*(p-1)
        assert sum(z <= bound for z in values) <= len(values)*one_sided(mu, var, bound)
    return dict(p=p, tails=2**m, weight_layers=len(buckets),
                total=sum(map(sum, buckets.values())),
                total_squares=sum(z*z for row in buckets.values() for z in row))


def positive():
    p = 23
    masks = (0x6c9b1a, 0x7f2dec, 0xebd70, 0x71428e)
    a, b, c, d = [[1-2*((mask >> i) & 1) for i in range(p)] for mask in masks]
    f = [0]+d[1:]
    assert f[1:] == f[:0:-1] and c[0] == d[0] == 1 and c[1:] == [-x for x in f[1:]]
    for j in range(p):
        assert sum(x[i]*x[(i+j) % p] for i in range(p) for x in (a, b, c, d)) == 4*p*(j == 0)
    t = sum(f)
    assert t > 0

    def energy(x):
        return sum(sum(x[i]*f[(j-i) % p] for i in range(p))**2 for j in range(p))

    z = energy(f)
    sums = [abs(sum(x)) for x in (a, b)]
    basic, tight = limits(p, t, [sums])
    assert z <= tight and 2*z+energy(a)+energy(b) == 2*basic
    assert all(energy(x) >= front_lower_bound(p, abs(sum(x)), t) for x in (a, b))
    return dict(p=p, masks=list(map(hex, masks)), z=z, basic=basic, tightened=tight)


def solve():
    p = 863
    m, data = p//2, intersections(p)
    fronts = defaultdict(list)
    for a in range(1, isqrt(4*p-2)+1, 2):
        for b in range(a, isqrt(4*p-2-a*a)+1, 2):
            v = (4*p-2-a*a-b*b)//2
            if isqrt(v)**2 == v and isqrt(v) % 4 == 2:
                fronts[isqrt(v)].append((a, b))
    assert sorted(fronts) == [2, 10, 22, 26, 34, 38] and sum(map(len, fronts.values())) == 10
    layers, totals = [], Counter()
    for t, choices in sorted(fronts.items()):
        r = (p-1-t)//4
        assert 2*(m-2*r) == t
        size = comb(m, r)
        mu, var = moments(p, r, data)
        row = dict(t=t, negative_pairs=r, front_abs_sums=choices, size=size,
                   mean=str(mu), variance=str(var))
        totals["allowed_sums"] += size
        for key, bound in zip(("basic", "tightened"), limits(p, t, choices)):
            prob = one_sided(mu, var, bound)
            maximum = size*prob.numerator//prob.denominator
            assert 0 < maximum < size and mu > bound
            row[key] = dict(threshold=bound, probability_upper=str(prob), count_upper=maximum)
            totals[key] += maximum
        layers.append(row)
    directions = 2**(m-1)
    ratios = {key: str(Fraction(count, directions)) for key, count in totals.items()}
    for key, ceiling in (("allowed_sums", 386868132776), ("basic", 20444580691),
                         ("tightened", 20346587114)):
        assert (ceiling-1)*directions < 10**12*totals[key] < ceiling*directions
    return dict(source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                small_primes=[exhaustive(q) for q in (11, 13, 17, 19, 23, 29)],
                positive=positive(), p=p, intersections=data, layers=layers, all_directions=directions,
                counts=dict(totals), fractions_of_all=ratios)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    result = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
    print(result["intersections"])
    for layer in result["layers"]:
        print(layer["t"], layer["mean"], layer["variance"], layer["tightened"]["threshold"],
              str(Fraction(layer["tightened"]["probability_upper"])))
    print(result["counts"])
    print({k: float(Fraction(v)) for k, v in result["fractions_of_all"].items()})
