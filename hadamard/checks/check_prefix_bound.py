"""Rebuild all moment polynomials by evaluation in 17 cyclic group rings."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import comb, factorial, gcd, prod
from pathlib import Path

from reflection_pair import P59_ROWS, P73_ROWS, gram_check, parse_row
from twin_completion import turyn


def ramanujan(n):
    a = {}
    for d in range(1, n+1):
        if n % d:
            continue
        # Primitive-character sum = all characters minus proper orders.
        vals = [d*int(i % d == 0) for i in range(n)]
        for e, v in a.items():
            if d % e == 0:
                vals = [x-y for x, y in zip(vals, v)]
        a[d] = vals
    return a[n]


def cyclic_moments(n):
    # Average the even powers of sum eps_i (X^i+X^-i) in Z[C_n].
    table = [[0]*n for _ in range(18)]
    table[0][0] = 1
    for i in range(n):
        for j in range(17, 0, -1):
            dst = table[j]
            for h in range(1, j+1):
                src = table[j-h]
                choose = comb(2*j, 2*h)
                for k in range(2*h+1):
                    d = (i*(2*k-2*h)) % n
                    c = choose*comb(2*h, k)
                    for t, u in enumerate(src):
                        dst[(t+d) % n] += c*u
    kernel = ramanujan(n)
    out = []
    for j, v in enumerate(table):
        numerator = sum(x*y for x, y in zip(v, kernel))
        denominator = kernel[0]*comb(2*j, j)
        assert numerator % denominator == 0
        out.append(numerator//denominator)
    # Two balanced pairings contribute n^2 each. The real signs have kappa_4 = -2.
    assert out[:3] == [1, n, 2*n*(n-1)]
    return out


def poly_eval(v, n):
    return sum(Fraction(c)/n**i for i, c in enumerate(v))


def check_one(n, certs):
    single = cyclic_moments(n)
    current = [1]+[0]*17
    for r, cert in enumerate(certs, 1):
        assert r == cert["r"]
        current = [sum(comb(j, k)*single[k]*current[j-k] for k in range(j+1))
                   for j in range(18)]
        a, b = 0, 0
        for degree in (2, 4):
            for indices in product(range(5), repeat=degree):
                d = sum(indices)
                coeff = prod(cert["coeffs"][k] for k in indices)*n**(16-d)
                if degree == 2:
                    coeff *= 2*10**14
                a += (1 if degree == 2 else -1)*coeff*current[d+1]
                b += coeff*current[d]*n
        assert len(cert["alpha"]) <= 17 and len(cert["beta"]) <= 16
        assert poly_eval(cert["alpha"], n) == Fraction(a, 2*10**28*n**17)
        assert poly_eval(cert["beta"], n) == Fraction(b, 2*10**28*n**17)
    return single


def audit(c, gamma):
    a, b = [list(map(Fraction, c[name])) for name in ("alpha", "beta")]
    r = c["r"]
    amin = 2*a[0]-poly_eval(map(abs, a), 863)
    bmax = poly_eval(map(abs, b), 863)
    assert amin == Fraction(c["alpha_min"]) and bmax == Fraction(c["beta_max"])

    def lower(x, y, size, g, key):
        assert 0 < 2*x <= r and y >= 0
        # Three reciprocal weights from Cauchy-Schwarz, before simplification.
        denom = 3+(r-x)/(g*x)+2*(1-g)/g
        s = (1/denom-y)*12/7
        assert 0 < s < 1 and s == Fraction(c[key])
        return size*s*(6+s)/12

    bound = lower(amin, (1+r)*bmax/r, r, gamma, "s_min")
    assert bound == Fraction(c["lower"]) and 10**6*bound > (0, 9713, 15192, 18679)[r]
    used = 4*862 if r == 3 else (r+1)*863
    rate = lower(poly_eval(a, 863), used*poly_eval(b, 863)/(863*r), 863*r,
                 Fraction(862, 863), "s_863")
    assert rate == Fraction(c["rate"]) and rate > 0
    # Check the final strict bound without rounding the exponential to an integer.
    ex = Fraction(1)
    for j in range(60, 0, -1):
        ex = 1+ex*rate/j
    q = 2**431
    denominator = (0, 12862, 3600656, 172316166)[r]
    assert c["prefix_denominator"] == denominator and c["full_denominator"] == q*denominator
    assert ex > denominator and ex // 1 == c["exp_floor"] == denominator
    mod8 = Fraction(q**(1+c["r"])-1, q**(2+c["r"]))
    assert c["conditional_denominator"] == denominator and mod8 == Fraction(c["mod8_min"])
    assert (q-1)/ex+Fraction(2*q-1, q) < q*q*mod8/denominator
    return dict(r=c["r"], denominator=denominator, lower=str(bound))


def mod8_distribution(n):
    # Integer correlations / 4, centred at the zero-shift contribution n.
    from collections import Counter
    hist = Counter()
    for mask in range(1 << (n-1)):
        a = [1-2*((mask >> i) & 1) for i in range(n)]
        key = 0
        for t in range(1, n//2+1):
            z = sum(x*a[(i+t) % n] for i, x in enumerate(a))-n
            assert z % 4 == 0
            key |= ((z//4) % 2) << (t-1)
        hist[key] += 1
    size, q = 1 << (n-1), 1 << (n//2)
    assert len(hist) == q
    # Count local fields by exact additive order, independently of the orbit walk.
    fields = []
    for d in range(3, n+1, 2):
        if n % d:
            continue
        h = next(i for i in range(1, d) if pow(2, i, d) in (1, d-1))
        phi = sum(gcd(k, d) == 1 for k in range(1, d))
        assert phi % (2*h) == 0
        sign = 1 if pow(2, h, d) == 1 else -1
        fields.extend([(2**h, sign)]*(phi//(2*h)))
    assert prod(f for f, _ in fields) == q
    row = {0: 1}
    stats = []
    for s in range(1, 5):
        row = {x: sum(h*row.get(x ^ y, 0) for y, h in hist.items()) for x in range(q)}
        assert sum(row.values()) == size**s
        expected = Counter({1: 1})
        for f, sign in fields:
            bias = (sign*f)**s
            zero, other = (f**(2*s)+(f-1)*bias)//f, (f**(2*s)-bias)//f
            tmp = Counter()
            for v, multiplicity in expected.items():
                tmp[v*zero] += multiplicity
                tmp[v*other] += multiplicity*(f-1)
            expected = tmp
        assert min(expected) > 0 and Counter(row.values()) == expected
        stats.append(sorted(expected.items()))
        if n in (3, 5, 7, 11, 13):
            sign = 1 if n == 7 else -1
            assert all(v*q == size**s + (q*int(x == 0)-1)*(sign*q)**s
                       for x, v in row.items())
    return dict(n=n, targets=q, min_four=min(row.values()), max_four=max(row.values()),
                counts_by_s=stats)


def positive(words):
    rows = [parse_row(w) for w in words]
    n = len(rows[0])
    assert all(len(row) == n for row in rows)
    norms = []
    for row in rows:
        orient = (-1)**row.count(-1)
        s = {i for i, v in enumerate(row) if v != orient}
        assert len(s) % 2 == 0
        norms.append([len(s & {(i+d) % n for i in s}) % 2 for d in range(n)])
    for d in range(n):
        assert sum(u[d] for u in norms) % 2 == int(d != 0)
        total = sum(v*row[(i+d) % n] for row in rows for i, v in enumerate(row))
        assert total == 4*n*int(d == 0)
    return dict(n=n, sums=list(map(sum, rows)), gram_pairs=gram_check(rows),
                binary_norm_weights=list(map(sum, norms)))


def solve():
    record = Path(__file__).with_name("prefix_bound.json")
    data = json.loads(record.read_bytes())
    assert sha256(record.with_suffix(".py").read_bytes()).hexdigest() == data["source_sha256"]
    certs = data["certificates"]
    assert len(certs) == 3
    gamma = min(Fraction(sum(n//gcd(k, n) > 17 for k in range(n)), n)
                for n in range(863, 1961, 2))
    assert gamma == Fraction(data["gamma_min"]) == Fraction(904, 935)
    assert 1-Fraction(65, 1961) >= gamma and data["taylor_degree"] == 60
    assert all(2**k % 863 not in (1, 862) for k in range(1, 431)) and 2**431 % 863 == 1
    assert all(863 % d for d in range(2, 30))
    a, f, _, _ = turyn(1733)
    rows = [a, a, [1]+f[1:], [1]+[-t for t in f[1:]]]
    words = ["".join("1" if t == 1 else "-" for t in row) for row in rows]
    assert len(a) == 867 and all(set(row) == {1, -1} for row in rows)
    files = ("check_prefix_bound.py", "moment_orbits.py", "colour_lift.py", "reflection_pair.py",
             "twin_completion.py")
    return dict(source_sha256={s: sha256(record.with_name(s).read_bytes()).hexdigest() for s in files},
                certificate_sha256=sha256(record.read_bytes()).hexdigest(),
                unnormalized={n: check_one(n, certs) for n in range(19, 52, 2)},
                inequalities=[audit(c, gamma) for c in certs],
                norm_sums=[mod8_distribution(n) for n in range(3, 16, 2)],
                known=[positive(P59_ROWS), positive(P73_ROWS), positive(words)],
                turyn_1733=words)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    data = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf8")
    print(len(data["unnormalized"]), data["inequalities"], data["known"])
