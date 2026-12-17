"""Check the local sign argument, the norm product, and a large prime certificate."""
from hashlib import sha256
from itertools import count
import json
from math import gcd, isqrt, prod
from pathlib import Path


def prime(v):
    return v == 2 or (v > 2 and v % 2 and all(v % t for t in range(3, isqrt(v)+1, 2)))


def chi4(t):
    assert t % 2
    return 1 if t % 4 == 1 else -1


def stabilizers(limit):
    checked = 0
    extra = []
    for d in range(3, limit+1, 2):
        units = [u for u in range(1, 2*d, 2) if gcd(d, u) == 1]
        signs = {u: chi4(u) for u in units}
        assert all(signs[2*d-u] == signs[u] for u in units)
        for a in units:
            checked += 1
            if not all(signs[a*t % (2*d)] == signs[a]*signs[t] for t in units):
                continue
            if a == 1 or a > d:
                continue
            wrap = [x for x in range(2*d-2*a+1, 2*d, 2) if gcd(x*(x+2*a), d) == 1]
            assert wrap == [2*d-a]
            assert not any(2*d < a*t < 4*d for t in units)
            tau = sum(d % t == 0 for t in range(1, d+1))
            assert a <= 2*tau**4 and d <= a*tau**2
            extra.append([d, a])
    return dict(max_d=limit, odd_moduli=(limit-1)//2, units=checked,
                nontrivial_pairs_up_to_sign=extra)


def mul(q, D, x, y):
    a, b = x
    c, e = y
    return (a*c+D*b*e) % q, (a*e+b*c) % q


def power(q, D, x, k):
    y = (1, 0)
    while k:
        if k % 2:
            y = mul(q, D, y, x)
        x = mul(q, D, x, x)
        k //= 2
    return y


def gamma(q, D, z):
    v = pow(1-D*z*z, -1, q)
    return (1+D*z*z)*v % q, 2*z*v % q


def row(q):
    n = (q+1)//2
    D = next(t for t in count(2) if pow(t, n-1, q) == q-1)
    for z in range(1, q):
        g = gamma(q, D, z)
        values = [(1, 0)]
        for _ in range(n):
            values.append(mul(q, D, values[-1], g))
        if values[n] == (1, 0) and len(set(values[:n])) == n:
            squares = {t*t % q for t in range(1, q)}
            assert all(b for _, b in values[1:n])
            return [0]+[1 if b in squares else -1 for _, b in values[1:n]]
    raise AssertionError("no generator")


def products(limit):
    cases = cosets = nontrivial = 0
    for n in range(3, limit+1, 2):
        q = 2*n-1
        if not prime(q):
            continue
        cases += 1
        f = row(q)
        for t in range(3, n+1, 2):
            if n % t:
                continue
            step = n//t
            for i in range(step):
                values = f[i::step]
                assert len(values) == t
                assert prod(values) == chi4(t)*f[t*i]
                cosets += 1
                nontrivial += i != 0
    return dict(max_n=limit, parameters=cases, cosets=cosets, nonzero_products=nontrivial)


def large_case():
    r, s, p = 100000007, 300000619, 158329674399749
    assert r < s < p and all(prime(t) for t in (r, s, p))
    n = r*s*p
    q = 2*n-1
    D = z = 5
    assert gcd(2*D, q) == 1
    g = gamma(q, D, z)
    assert (g[0]**2-D*g[1]**2) % q == 1
    assert power(q, D, g, q+1) == (1, 0)
    residues = {}
    for t in (2, r, s, p):
        a, b = power(q, D, g, (q+1)//t)
        assert gcd(a-1, q) == 1
        residues[str(t)] = [a, b]
    # The certificate above forces q+1 to divide ell-1 or ell+1 for each prime ell | q.
    tau = 8
    L = 36*tau**14
    assert r < s < L < p < r*s and p-L == 5
    divisors = [1, r, s, p, r*s, r*p, s*p, n]
    assert not any(min(t for t in (r, s, p) if (n//m) % t == 0) > L*m
                   for m in divisors if m != n)
    M = r*s
    assert n <= (15*tau**11*M**2)**2
    return dict(n=n, order=4*n, factors=[r, s, p], q=q, tau=tau,
                threshold=L, excess=p-L, small_divisor_lcm=M,
                norm_certificate=dict(D=D, z=z, g=g, powers_at_index_q_plus_1_over_t=residues))


def solve():
    return dict(source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                stabilizers=stabilizers(999), products=products(499), example=large_case())


if __name__ == "__main__":
    assert __debug__
    result = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(result["stabilizers"], result["products"], result["example"]["order"])
