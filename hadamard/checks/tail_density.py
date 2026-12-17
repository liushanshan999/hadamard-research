"""Exact audits for spectral screening of even punctured sign sequences."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import factorial, gcd
from pathlib import Path


def bound(n):
    a = 48*(n-3)**2
    return Fraction(a, a+(n-1)*(n-5)**2)


def coefficients(n):
    """Enumerate ordered additive quadruples, indexing monomials by parity masks."""
    masks = [1 << min(i, n-i) for i in range(n)]
    poly = Counter()
    for i, j, k in product(range(1, n), repeat=3):
        h = (-i-j-k) % n
        if h:
            poly[masks[i] ^ masks[j] ^ masks[k] ^ masks[h]] += 1
    mean = poly.pop(0)
    assert mean == 3*(n-1)*(n-2)
    assert all(mask.bit_count() in (2, 4) and 0 < c <= 48 for mask, c in poly.items())
    assert sum(poly.values()) == (n-1)*(n-3)**2
    var = sum(c*c for c in poly.values())
    assert var <= 48*(n-1)*(n-3)**2
    return dict(n=n, mean=mean, variance=var, nonconstant_histogram=sorted(Counter(poly.values()).items()))


def psd(row):
    """Integer Schur complements for a symmetric circulant matrix."""
    n = len(row)
    assert row[1:] == row[:0:-1]
    a = [[row[(i-j) % n] for j in range(n)] for i in range(n)]
    for k in range(n):
        pivot = a[k][k]
        if pivot < 0:
            return False
        if not pivot:
            if any(a[k][k+1:]):
                return False
            continue
        # A positive scalar factor does not affect positive semidefiniteness.
        scale = 0
        for i in range(k+1, n):
            for j in range(i, n):
                a[i][j] = pivot*a[i][j]-a[k][i]*a[k][j]
                scale = gcd(scale, a[i][j])
        if scale > 1:
            for i in range(k+1, n):
                for j in range(i, n):
                    a[i][j] //= scale
    return True


def conv(a, b):
    n = len(a)
    return [sum(x*b[(t-i) % n] for i, x in enumerate(a)) for t in range(n)]


def coupling(m, good):
    """Build the entire conditional law of Y given X for small cubes."""
    counts = Counter(y[:j] for y in good for j in range(m+1))
    biases = {s: Fraction(counts[s+(1,)], c) for s, c in counts.items() if len(s) < m}
    bias_cost = sum(2*counts[s]*(b-Fraction(1, 2))**2 for s, b in biases.items())/len(good)
    marginal = Counter()
    cost = 0
    for x in product((-1, 1), repeat=m):
        law = {(): Fraction(1)}
        for sign in x:
            updated = {}
            for s, prob in law.items():
                b = biases[s]
                flip = max(0, sign*(1-2*b))
                if flip != 1:
                    updated[s+(sign,)] = prob*(1-flip)
                if flip:
                    updated[s+(-sign,)] = prob*flip
            law = updated
        assert sum(law.values()) == 1
        marginal.update(law)
        cost += sum(sum(v for y, v in law.items() if x[i] != y[i])**2 for i in range(m))
    assert set(marginal) == set(good) and set(marginal.values()) == {Fraction(2**m, len(good))}
    cost = Fraction(cost, 2**m)
    assert cost <= bias_cost
    return dict(mean_squared_mismatches=str(cost), mean_bias_cost=str(bias_cost))


def exhaustive(n, coeff):
    m = n//2
    total = 2**m
    sums = [[0]*n for _ in range(5)]
    good = []
    quartic_pass = sum_z = sum_zz = 0
    for x in product((-1, 1), repeat=m):
        f = (0, *x, *x[::-1])
        r = [sum(a*f[(i+t) % n] for i, a in enumerate(f)) for t in range(n)]
        fourth = conv(r, r)
        z = sum(a*a for a in r)
        assert z == fourth[0]
        sum_z += z
        sum_zz += z*z
        sixth = conv(fourth, r)
        eighth = conv(fourth, fourth)
        for acc, power in zip(sums, (r, fourth, sixth, eighth, conv(sixth, fourth))):
            for i, v in enumerate(power):
                acc[i] += v
        passes = z <= (2*n-1)*(n-1)
        quartic_pass += passes
        if psd([(2*n-1)*(i == 0)-a for i, a in enumerate(r)]):
            assert passes
            good.append(x)
    assert sum_z == total*coeff["mean"]
    assert sum_zz == total*(coeff["variance"]+coeff["mean"]**2)
    if n > 5:
        assert Fraction(quartic_pass, total) <= bound(n)
    # Subtracting a constant row changes only the zero frequency.
    for acc, exact in zip(sums[:2], (n-2, 3*n*n-18*n+28)):
        assert len(set(acc[1:])) == 1 and acc[0]-acc[1] == exact*total
    # Multiply by n before removing the constant mode, so no rounding occurs.
    for j, (acc, cap) in enumerate(zip(sums[2:], (15, 105, 945)), 3):
        dc = sum(acc)
        assert psd([cap*n**(j+1)*total*(i == 0)-n*a+dc for i, a in enumerate(acc)])
    sixth = sums[2]
    dc = sum(sixth)
    lower = (15*n-180)*n**2*total
    assert psd([n*a-dc-lower*(n*(i == 0)-1) for i, a in enumerate(sixth)])
    data = dict(n=n, oriented=total, quartic_pass=quartic_pass, spectral_pass=len(good))
    if n <= 13 and good:
        data["coupling"] = coupling(m, good)
    return data


def solve():
    assert psd([1, 1, 1]) and not psd([0, 1, 1]) and not psd([1, 2, 2])
    audits = [coefficients(n) for n in (*range(3, 32, 2), 35, 45, 75)]
    tests = [exhaustive(c["n"], c) for c in audits if c["n"] <= 21]
    n = 863
    ratio = bound(n)
    assert ratio == Fraction(1479200, 27919757)
    assert 1-ratio > Fraction(947, 1000)
    assert (11025-4545-1410)**2 > 4*4545*1410
    rate = Fraction(n-1, 88200)*Fraction(19*n-284, n)**2
    partial = sum(rate**j/factorial(j) for j in range(10))
    assert partial > 30
    return dict(source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                quadruples=audits, exhaustive=tests,
                order3452=dict(n=n, directions=2**430, quartic_upper_bound=str(ratio),
                               quartic_directions_at_most=(2**430*ratio)//1,
                               simple_exponential_rate=str(Fraction(n-1, 1920)),
                               improved_rate=str(rate), exp_partial_sum_degree9=str(partial),
                               spectral_strict_upper_bound="1/30", spectral_directions_at_most=2**430//30))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    result = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
    for trial in result["exhaustive"]:
        print(trial)
    print(result["order3452"])
