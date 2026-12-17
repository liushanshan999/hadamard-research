"""Exact certificates for arbitrary ordered cyclic prefixes. Standard library only."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from math import comb, factorial, gcd
from pathlib import Path


DEG = 17
COEFFS = {
    1: (126587, -870492, 852365, -103837, 3105),
    2: (467528, -1179938, 606944, -56544, 1415),
    3: (883067, -1332833, 468758, -35928, 797),
}


def add(a, b):
    out = [F(0)]*max(len(a), len(b))
    for i, t in enumerate(a):
        out[i] += t
    for i, t in enumerate(b):
        out[i] += t
    return out


def scale(a, k):
    return [k*t for t in a]


def mul(a, b):
    out = [F(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def value(poly, x):
    acc = F(0)
    for t in reversed(poly):
        acc = acc*x+t
    return acc


def moments():
    # Cumulants of a sign, followed by exp(sum kappa[2j] z^j x^(j-1)/(j!)^2).
    kappa, coeff = [0], [[F(1)]]
    for j in range(1, DEG+1):
        kappa.append(1-sum(comb(2*j-1, 2*h-1)*kappa[h] for h in range(1, j)))
        v = []
        for h in range(1, j+1):
            v = add(v, [F(0)]*(h-1)+scale(coeff[j-h], F(h*kappa[h], j*factorial(h)**2)))
        coeff.append(v)
    single = [scale(c, factorial(i)**2) for i, c in enumerate(coeff)]
    result = {1: single}
    for r in (2, 3):
        combined = []
        for j in range(DEG+1):
            poly = []
            for h in range(j+1):
                poly = add(poly, scale(mul(single[h], result[r-1][j-h]), comb(j, h)))
            combined.append(poly)
        result[r] = combined
    for r, rows in result.items():
        for j, poly in enumerate(rows):
            assert poly[0] == factorial(r+j-1)//factorial(r-1)
            assert all(x.denominator == 1 for x in poly)
    return result


def projection(r, table):
    p = scale(COEFFS[r], F(1, 10**7))
    w = mul(p, p)
    half = scale(mul(w, w), F(1, 2))
    alpha = [0]+add(w, scale(half, -1))
    beta = add(w, half)

    def mean(poly):
        ans = []
        for j, coeff in enumerate(poly):
            ans = add(ans, scale(table[r][j], coeff))
        return ans

    return mean(alpha), mean(beta)


def orbit_sizes(n):
    left = set(range(1, n//2+1))
    while left:
        start = min(left)
        x, h = start, 0
        while min(x, n-x) in left:
            left.remove(min(x, n-x))
            x = 2*x % n
            h += 1
        assert x in (start, n-start)
        yield h, x != start


def exact_mod2(n):
    """Direct parity of integer negative-set overlaps, compared with field products."""
    seen = Counter()
    for i in range(1 << (n-1)):
        word = [i >> j & 1 for j in range(n-1)]+[i.bit_count() % 2]
        norm = tuple(sum(word[j]*word[(j+t) % n] for j in range(n)) % 2
                     for t in range(1, 1+n//2))
        seen[norm] += 1
    hist = Counter({1: 1})
    for h, swap in orbit_sizes(n):
        q = 2**h
        zero, positive = (1, q+1) if swap else (2*q-1, q-1)
        nxt = Counter()
        for v, count in hist.items():
            nxt[v*zero] += count
            nxt[v*positive] += count*(q-1)
        hist = nxt
    assert hist == Counter(seen.values())
    assert len(seen) == 2**(n//2)
    return dict(n=n, largest=max(hist), frequencies=sorted(hist.items()))


def good_fraction():
    phi = {h: sum(gcd(j, h) == 1 for j in range(1, h+1)) for h in range(1, DEG+1, 2)}
    assert sum(phi.values()) == 65 and 65*935 <= 31*1961
    worst = min((1-F(sum(v for h, v in phi.items() if n % h == 0), n), n)
                for n in range(863, 1961, 2))
    assert worst == (F(904, 935), 935)
    return worst[0]


def certificate(r, table, gamma_min):
    a, b = projection(r, table)
    x = F(1, 863)
    assert len(a) <= DEG and len(b) < DEG
    def entropy_rate(m, gamma, alpha, beta, budget):
        assert 0 < 2*alpha <= r and beta >= 0 and 0 < gamma < 1
        cost = gamma*alpha/(r+(1+gamma)*alpha)
        s = F(12, 7)*(cost-budget*beta/r)
        assert 0 < s < 1
        return s, m*(s/2+s*s/12)

    amin = a[0]-value(list(map(abs, a[1:])), x)*x
    bmax = value(list(map(abs, b)), x)
    small, low = entropy_rate(r, gamma_min, amin, bmax, r+1)
    gamma = 862*x
    budget = 4*gamma if r == 3 else r+1
    exact, rate = entropy_rate(863*r, gamma, value(a, x), value(b, x), budget)
    partial = sum(rate**j/factorial(j) for j in range(61))
    threshold = (0, 12862, 3600656, 172316166)[r]
    assert 10000*low > (0, 97, 151, 186)[r] and threshold < partial < threshold+1
    q = 2**431
    count = (q-1)/(q*q*partial)+F(2*q-1, q**3)
    # The exact probability of passing mod 8 is at least (1-q^(-r-1))/q.
    mod8 = F(1, q)*(1-F(1, q**(r+1)))
    assert count < mod8/threshold < F(1, threshold*q)
    return dict(r=r, coeffs=COEFFS[r], alpha=list(map(str, a)), beta=list(map(str, b)),
                alpha_min=str(amin), beta_max=str(bmax), s_min=str(small), s_863=str(exact),
                lower=str(low), rate=str(rate), exp_floor=partial//1,
                prefix_denominator=threshold, full_denominator=threshold*q,
                conditional_denominator=threshold, mod8_min=str(mod8))


def solve():
    table = moments()
    gamma = good_fraction()
    assert list(orbit_sizes(863)) == [(431, False)]
    return dict(source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                gamma_min=str(gamma), taylor_degree=60,
                certificates=[certificate(r, table, gamma) for r in (1, 2, 3)],
                binary=[exact_mod2(n) for n in range(3, 16, 2)])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    data = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf8")
    for rec in data["certificates"]:
        print(rec["r"], float(F(rec["lower"])), float(F(rec["rate"])), rec["exp_floor"])
