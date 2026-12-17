"""Independent exact checks for the two-support lemma and Turyn prime inputs."""
from hashlib import sha256
from math import comb, gcd, isqrt, lcm, prod
import json
from pathlib import Path


def divisors(n):
    return [d for d in range(1, n+1) if not n % d]


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def cyclotomic(n):
    polys = {}
    for d in divisors(n):
        a = [-1]+[0]*(d-1)+[1]
        for e, f in polys.items():
            if d % e:
                continue
            quotient = [0]*(len(a)-len(f)+1)
            for i in reversed(range(len(quotient))):
                u = quotient[i] = a[i+len(f)-1]
                for j, v in enumerate(f):
                    a[i+j] -= u*v
            assert not any(a)
            a = quotient
        assert a[-1] == 1
        polys[d] = a
    return polys


def powers(d, f):
    v = [1]+[0]*(len(f)-2)
    out = []
    for _ in range(d):
        out.append(v)
        v = [a-v[-1]*b for a, b in zip([0]+v[:-1], f[:-1], strict=True)]
    assert v == out[0]
    return out


def eliminate(x, z, i):
    if not x[i]:
        return x
    y = [z[i]*a-x[i]*b for a, b in zip(x, z, strict=True)]
    scale = gcd(*y) or 1
    return [v//scale for v in y]


def echelon(rows):
    pivots = {}
    for row in rows:
        x = list(row)
        for i, z in pivots.items():
            x = eliminate(x, z, i)
        if any(x):
            j = next(i for i, t in enumerate(x) if t)
            for i in list(pivots):
                pivots[i] = eliminate(pivots[i], x, j)
            pivots[j] = x
    return pivots


def kernel(rows, size):
    pivots = echelon(rows)
    scale = lcm(*(z[i] for i, z in pivots.items()))
    for j in range(size):
        if j in pivots:
            continue
        x = [0]*size
        x[j] = scale
        for i, z in pivots.items():
            x[i] = -z[j]*(scale//z[i])
        assert all(not sum(a*b for a, b in zip(x, row, strict=True)) for row in rows)
        yield x


def spaces(n):
    # Enforce vanishing directly by division by each forbidden cyclotomic polynomial.
    table = {d: powers(d, f) for d, f in cyclotomic(n).items()}
    columns = {r: [i for i in range(n) if n//gcd(i, n) <= r] for r in table}
    ranks = []
    tests = restricted = 0
    for r, cols in columns.items():
        matrices = {e: list(zip(*(p[i % e] for i in cols), strict=True)) for e, p in table.items()}
        for d in table:
            rows = [row for e, mat in matrices.items() if e > d for row in mat]
            basis = list(kernel(rows, len(cols)))
            ranks.append([r, d, len(basis)])
            assert bool(basis) == any(b*c % n == 0 and b <= r and c <= d
                                      for b in table for c in table)
            for e, mat in matrices.items():
                if e > d or not basis:
                    continue
                allowed = [t for t in table if n*t <= r*d and e % t == 0]
                span = echelon(table[e][j] for t in allowed for j in range(0, e, e//t))
                for x in basis:
                    value = [sum(a*b for a, b in zip(x, row, strict=True)) for row in mat]
                    if any(value) and len(span) < len(value):
                        restricted += 1
                    for i, z in span.items():
                        value = eliminate(value, z, i)
                    assert not any(value)
                    tests += 1
    return dict(n=n, dimensions=ranks, image_tests=tests, nonzero_in_proper_subspace=restricted)


def multiply(g, h, q, D):
    a, b = g
    c, d = h
    return ((a*c+D*b*d) % q, (a*d+b*c) % q)


def power(g, k, q, D):
    acc = (1, 0)
    while k:
        if k % 2:
            acc = multiply(acc, g, q, D)
        g = multiply(g, g, q, D)
        k //= 2
    return acc


def small(q):
    n = (q+1)//2
    ds = divisors(n)
    D = next(d for d in range(2, q) if pow(d, n-1, q) == q-1)
    circle = [(a, b) for a in range(q) for b in range(q) if (a*a-D*b*b) % q == 1]
    assert len(circle) == 2*n
    g = next(z for z in circle if power(z, n, q, D) == (1, 0) and
             all(power(z, d, q, D) != (1, 0) for d in ds[:-1]))
    orbit = [power(g, i, q, D) for i in range(n)]
    chi = {j: (pow(j, n-1, q)+1) % q-1 for j in range(q)}
    A, F = ([chi[z[j]] for z in orbit] for j in (0, 1))
    assert F[0] == 0 and all(abs(a) == 1 for a in A+F[1:])
    checks = peak = 0
    for t in range(n):
        assert sum(u[i]*u[(i+t) % n] for i in range(n) for u in (A, F)) == q*(t == 0)
        for j, row in enumerate((A, F)):
            actual = tuple(sum(row[i]*orbit[-i*t % n][v] for i in range(n)) % q for v in (0, 1))
            h = ((t+n-1)*pow(2, -1, n)) % n
            scale = pow(2, n-1, q)*(pow(D, (n-1)//2, q) if j else 1)
            expected = n*pow(scale, -1, q)*(-1)**(h*j)*comb(n-1, h) % q
            assert expected and actual == (expected, 0)
        if t:
            for d in ds:
                for j in range(d):
                    val = sum(F[i]*F[(i+t) % n] for i in range(j, n, d))
                    assert val*val <= 4*q
                    peak = max(peak, abs(val))
                    checks += 1
    return dict(n=n, q=q, D=D, g=g, character_sums=checks, max_abs=peak, transform_values=2*n)


def large():
    factors = [158329674399749, 158329674399847, 158329674400619]
    assert len(set(factors)) == 3 and all(prime(p) for p in factors)
    n = prod(factors)
    q = 2*n-1
    T = 8
    assert min(factors) > 36*T**14 and n > (15*T**11)**2
    # Norm-one certificate over Z/qZ. It gives order q+1 modulo every prime dividing q.
    for D in range(2, 100):
        if gcd(D*(1-D), q) != 1:
            continue
        t = pow(1-D, -1, q)
        g = ((1+D)*t % q, 2*t % q)
        assert (g[0]**2-D*g[1]**2) % q == 1
        if power(g, q+1, q, D) != (1, 0):
            continue
        tests = {p: power(g, (q+1)//p, q, D) for p in (2, *factors)}
        if all(gcd(q, a-1, b) == 1 for a, b in tests.values()):
            return dict(n=n, q=q, factors=factors, T=T, M=1, D=D, g=g, powers=tests,
                        order=4*n, threshold_squared=(15*T**11)**2)
    raise AssertionError("No certificate found")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    cases = [spaces(n) for n in (9, 15, 21, 25, 27, 35, 45, 63, 75, 105, 135)]
    inputs = [small(q) for q in range(5, 242, 4) if prime(q)]
    large_input = large()
    source = Path(__file__)
    result = dict(source_sha256=sha256(source.read_bytes()).hexdigest(), spaces=cases,
                  classical_inputs=inputs, certified_parameter=large_input)
    source.with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
    print(len(cases), sum(len(c["dimensions"]) for c in cases),
          sum(c["image_tests"] for c in cases), sum(c["nonzero_in_proper_subspace"] for c in cases))
    print(len(inputs), sum(c["character_sums"] for c in inputs),
          sum(c["transform_values"] for c in inputs))
    print(large_input)
