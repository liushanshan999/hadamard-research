"""Exact checks for the balanced-digit family, including a spectral witness without floats."""
from hashlib import sha256
from itertools import product
import json
from math import isqrt, prod
from pathlib import Path
from struct import iter_unpack, pack

from chain_extrema import normalize
from long_chains import spectral
from moment_orbits import prime
from twin_completion import divisors, projection


def sign(x, p):
    r = x % p
    return 0 if not r else (1 if min(r, p-r) <= p//4 else -1)


def build(p, a, q):
    m, h = p**a, a//2
    columns = [sign(y, q) for y in range(q)]
    digits = range(-(p//2), p//2+1)
    by_x = {}
    for ds in product(digits, repeat=a):
        x = sum(v*p**i for i, v in enumerate(ds)) % m
        assert x not in by_x
        j = next((i for i, v in enumerate(ds, 1) if v), 0)
        u = sign(ds[j-1], p) if j else 0
        g = prod(sign(v, p) or 1 for v in ds[h:]) - (u if j == a else 0)
        assert abs(g) == int(j != a)
        by_x[x] = (j, u, g)
    assert len(by_x) == m and sum(columns) == 0
    f, tags = [], []
    for i in range(m*q):
        j, u, g = by_x[i % m]
        y = i % q
        f.append(u*int(not y or j == a)+g*columns[y])
        tags.append(h+1 if j == a else (j if not y and j <= h else 0))
    assert f[0] == 0 and set(f[1:]) == {-1, 1} and f[:0:-1] == f[1:] and not sum(f)
    return f, tags, columns


def packed_square(f):
    """Base 2^32 packs f+1 without carries. Fold once, then subtract J*J."""
    n = len(f)
    assert 4*n < 2**32 and sum(f) == 0
    x = int.from_bytes(pack(f"<{n}I", *(v+1 for v in f)), "little")
    linear = [v for v, in iter_unpack("<I", (x*x).to_bytes(8*n, "little"))]
    return [linear[i]+linear[i+n]-n for i in range(n)]


def energies(p, a, q):
    X, h = p**(a-1), a//2
    assert a >= 3 and p % 4 == q % 4 == 1 and prime(p) and prime(q)
    assert X < q < 2*X and q >= 29 and 9*q > 50*p
    n = p*X*q
    e = {p*X: p*X-p+(p-1)*q*q, n: n-1}
    for t in range(a):
        d = p**t
        e[d] = (d-1)*p**(2*(a-t))
        e[d*q] = e[d]+(q-1)*d*p**(2*max(h-t, 0))
    assert len(e) == 2*(a+1) and all(v <= 2*n-d-1 for d, v in e.items())
    return dict(sorted(e.items()))


def spectral_witness(t, scale, n):
    # A power bound would imply ||scale*T*v||^2 <= (2n-1)||v||^2. Use v=T*T.
    q = len(t)
    def conv(v):
        return [sum(x*v[(j-i) % q] for i, x in enumerate(t)) for j in range(q)]
    v = conv(t)
    lhs, rhs = scale**2*sum(z*z for z in conv(v)), (2*n-1)*sum(z*z for z in v)
    assert lhs > rhs > 0
    return dict(left=lhs, right=rhs)


def row_sums(n):
    target = 4*n-2
    pairs = []
    for b in range(1, isqrt(target//2)+1, 2):
        a = isqrt(target-b*b)
        if a*a+b*b == target:
            assert a <= n and a % 2
            pairs.append([a, b])
    return pairs


def audit(p, a, q):
    e = energies(p, a, q)
    f, tags, t = build(p, a, q)
    h, n = a//2, len(f)
    assert list(e) == divisors(n)
    assert e == {d: sum(z*z for z in projection(f, d)) for d in e}
    assert projection(f, q) == tuple(p**h*v for v in t)
    witness = spectral_witness(t, p**h, n)
    roots, stats = spectral(f, p, a, q)
    assert len(roots) == 2**(h+1) and 3*(h+1) <= 2*a+1
    w = packed_square(f)
    assert w[0] == n-1 and e == {d: sum(w[::d]) for d in e}
    for signs in product((-1, 1), repeat=h+1):
        eps = (1, *signs)
        g = [v*eps[tag] for v, tag in zip(f, tags)]
        roots.remove(normalize(g))
        assert packed_square(g) == w
    assert not roots
    return dict(p=p, a=a, q=q, n=n, **stats, energies=e, row_sums=row_sums(n),
                integer_witness=witness, square_sha256=sha256(pack(f"<{n}i", *w)).hexdigest())


def solve():
    files = ("compressed_family.py", "long_chains.py", "chain_extrema.py",
             "short_chains.py", "twin_glue.py", "twin_completion.py", "reflection_pair.py",
             "moment_orbits.py", "colour_lift.py")
    cases = [audit(5, a, q) for a, q in ((3, 29), (3, 41), (4, 137), (4, 157))]
    assert cases[1]["row_sums"] and cases[-1]["row_sums"]
    symbolic = []
    for p, stop in ((5, 12), (13, 7), (17, 7)):
        for a in range(3, stop+1):
            x = p**(a-1)
            q = next(j for j in range(x+4, 2*x, 4) if prime(j))
            e = energies(p, a, q)
            symbolic.append(dict(p=p, a=a, q=q, n=p*x*q, divisors=len(e),
                                 min_proper_slack=min(2*p*x*q-d-1-v for d, v in e.items()
                                                      if d < p*x*q)))
    return dict(source_sha256={s: sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
                               for s in files}, cases=cases, formulas_only=symbolic)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    data = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf8")
    for c in data["cases"]:
        print(c["n"], c["trials"], c["count"], c["row_sums"], c["integer_witness"])
    print("formula-only cases:", len(data["formulas_only"]))
