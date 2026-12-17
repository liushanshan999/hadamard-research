"""Count matched sign tables and check distinct squares of nontrivial replacements."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb, factorial, prod
from pathlib import Path
from random import Random
from struct import pack

from compressed_family import build, spectral_witness
from long_chains import spectral
from twin_completion import divisors, projection


def margin_pairs(p, m):
    """States aggregate ordered column words over permutations of their row counts."""
    choices = list(combinations(range(p), (p-1)//2))
    states = {(0,)*p: 1}
    for j in range(1, m+1):
        nxt = Counter()
        for state, count in states.items():
            for minus in choices:
                row = list(state)
                for i in minus:
                    row[i] += 1
                nxt[tuple(sorted(row))] += count
        states = nxt
        assert sum(states.values()) == len(choices)**j
    pairs = 0
    for state, count in states.items():
        orbit = factorial(p)//prod(factorial(c) for c in Counter(state).values())
        assert count % orbit == 0
        pairs += count**2//orbit
    assert pairs*(m+1)**p >= len(choices)**(2*m)
    return pairs


def bounds(p, a, q):
    n = p**a*q
    h, m = a//2, (q-1)//2
    L, M = p**h, p**(a-h)
    B = (L-1)//2
    eps = Fraction(4*sum(p**(a-t) for t in range(h+1, a)), B*m)
    assert eps == Fraction(4*(M-p), (p-1)*B*m)
    assert eps < Fraction(16*p, (p-1)*L*(L-1)) <= 1
    lower = (1-eps)**2*comb(M, M//2)**(B*(q-1))/(m+1)**(B*M)
    same = lower/(2*n)**(a-h-1)
    pairs = margin_pairs(p, m)
    exact = pairs**((p**(a-1)-1)//2)
    assert lower >= same > 1
    return dict(epsilon=str(eps), lower=str(lower), common_energies_lower=str(same),
                lower_log2_floor=int(lower).bit_length()-1,
                common_energies_log2_floor=int(same).bit_length()-1,
                matched_columns=pairs, identical_proper_compressions=exact,
                identical_proper_log2_floor=exact.bit_length()-1)


def half_table(p, a, q, t, level, rng):
    L, M = p**level, p**(a-level)
    m, B = (q-1)//2, (L-1)//2
    out = {}
    for r in range(1, B+1):
        for y in range(1, q):
            if t[y] == 1:
                minus = set(rng.sample(range(M), M//2))
                out[r, y] = tuple(-1 if j in minus else 1 for j in range(M))
    assert len(out) == B*m and all(sum(col) == 1 for col in out.values())
    energies = {}
    for k in range(level+1, a):
        step = p**(k-level)
        total = sum(sum(col[i::step])**2 for col in out.values() for i in range(step))
        assert 2*total <= 3*B*m*M
        energies[k] = total
    return out, energies


def substitute(f0, t, p, a, level, half, offset):
    q, L = len(t), p**level
    m, M = (q-1)//2, p**(a-level)
    pos = [y for y in range(q) if t[y] == 1]
    neg = [y for y in range(q) if t[y] == -1]
    assert len(pos) == len(neg) == m
    table = {}
    for r in range(1, (L+1)//2):
        # For the last level the prescribed column sign depends on the residue class.
        scale = 1
        if level == a-1:
            scale = sum(f0[i] for i in range(r, len(f0), L) if i % q == pos[0])
        assert abs(scale) == 1
        for j in range(M):
            x = r+j*L
            for k, y in enumerate(pos):
                z = scale*half[r, y][j]
                for col, value in ((y, z), (neg[(k+offset) % m], -z)):
                    table[x, col] = table[-x % (L*M), -col % q] = value
    assert len(table) == (L-1)*M*(q-1)
    f = [table.get((i % (L*M), i % q), z) for i, z in enumerate(f0)]
    assert f != f0 and f[0] == 0 and f[1:] == f[:0:-1] and all(abs(x) == 1 for x in f[1:])
    return f


def square(f):
    """The sign row delta+f has autocorrelation f*f + 2f + delta."""
    n = len(f)
    mask = sum(1 << i for i, z in enumerate(f) if z < 0)
    limit = (1 << n)-1
    out = []
    for i, z in enumerate(f):
        translated = ((mask << i) | (mask >> (n-i))) & limit
        out.append(n-2*(mask ^ translated).bit_count()-2*z-int(i == 0))
    return tuple(out)


def audit(q):
    p, a = 5, 3
    f0, _, t = build(p, a, q)
    n, h = len(f0), a//2
    rng = Random(n)
    base = {d: projection(f0, d) for d in divisors(n)}
    outputs = {square(f0)}
    sampled = []
    for level in (h, a-1):
        half, totals = half_table(p, a, q, t, level, rng)
        shared = None
        for offset in (0, 1):
            f = substitute(f0, t, p, a, level, half, offset)
            compressed = {d: projection(f, d) for d in base}
            changed = [d for d in base if d != n and compressed[d] != base[d]]
            assert changed == [p**k*q for k in range(level+1, a)]
            assert compressed[q] == tuple(p**h*z for z in t)
            w = square(f)
            assert w not in outputs and w[0] == n-1
            outputs.add(w)
            e = {d: sum(w[::d]) for d in base}
            assert all(v == sum(x*x for x in compressed[d]) <= 2*n-d-1 for d, v in e.items())
            assert shared is None or shared == e
            shared = e
            for k, total in totals.items():
                assert e[p**k*q] == e[p**k]+4*total+(q-1)*p**(k-h)
            roots, stats = spectral(f, p, a, q)
            assert len(roots) == 2**(h+1) and all(square(g) == w for g in roots)
            sampled.append(dict(level=level, offset=offset, half_energies=totals,
                                changed_proper_divisors=changed, energies=e,
                                trials=stats["trials"], root_pairs=len(roots),
                                row="0"+"".join("+" if x == 1 else "-" for x in f[1:]),
                                square_sha256=sha256(pack(f"<{n}i", *w)).hexdigest()))
    assert len(outputs) == 5 and sampled[0]["energies"] != sampled[-1]["energies"]
    return dict(n=n, p=p, a=a, q=q, seed=n, bounds=bounds(p, a, q),
                integer_witness=spectral_witness(t, p**h, n), replacements=sampled)


def solve():
    files = ("many_targets.py", "compressed_family.py", "long_chains.py",
             "chain_extrema.py", "short_chains.py", "twin_glue.py", "twin_completion.py",
             "reflection_pair.py", "moment_orbits.py", "colour_lift.py")
    cols = list(combinations(range(5), 2))
    for m in (1, 2, 3):
        direct = Counter(tuple(sum(i in col for col in word) for i in range(5))
                         for word in product(cols, repeat=m))
        assert margin_pairs(5, m) == sum(v*v for v in direct.values())
    return dict(source_sha256={s: sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
                               for s in files}, cases=[audit(q) for q in (29, 41)])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    result = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
    for case in result["cases"]:
        print(case["n"], {k: v for k, v in case["bounds"].items()
                          if k.endswith("_floor") or k in ("epsilon", "matched_columns")})
        print([r["energies"][25*case["q"]] for r in case["replacements"]])
