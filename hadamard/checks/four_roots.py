"""Compression, all integral roots and a three-shift obstruction at p^2 q."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb, isqrt
from pathlib import Path

from short_chains import join
from twin_completion import divisors, layers


def patterns():
    rows = {}
    for s in product(range(3), repeat=5):
        if tuple(dict.fromkeys(s)) != (0, 1, 2):
            continue
        image = [{s[i]} ^ {s[2]} ^ {s[i+3]} for i in (0, 1)]
        if all(len(x) == 1 for x in image):
            rows["".join(map(str, s))] = "".join(map(str, (*s[:3], *(x.pop() for x in image))))
    assert set(rows) == {"00012", "01020", "01021", "01112", "01221",
                         "01222", "01201", "01102", "01202"}
    return rows


def signed_digit(i, p):
    return (i+p//2) % p-p//2


def balanced(i, p):
    return 0 if i == 0 else (1 if abs(i) <= p//4 else -1)


def build(p, q, mixed):
    """Balanced low digit r. An optional column permutation depends on r."""
    assert p % 4 == q % 4 == 1 and p != q
    u, v, h = [], [], []
    for i in range(p*p*q):
        r, y = signed_digit(i, p), signed_digit(i, q)
        k = signed_digit((i-r)//p, p)
        u.append(balanced(r, p)*int(y == 0))
        v.append(balanced(k, p)*int(r == 0))
        col = balanced(y, q)
        if not r:
            h.append(col*int(not k))
        else:
            # Each positive column is paired with a negative one with the same shift.
            shift = (abs(r)+abs(y) % (q//4))*(1 if r > 0 else -1) if mixed else 0
            digit = signed_digit(k+shift, p)
            h.append(col*(balanced(digit, p) if digit else 1))
    for x in range(p*p):
        assert sum(h[x::p*p]) == 0
    for i in range(p*q):
        assert sum(h[i::p*q]) == balanced(signed_digit(i, q), q)
    for block, expected in zip((u, v, h), ({p, p*q}, {p*p}, {q, p*p*q})):
        assert block[1:] == block[:0:-1]
        assert {d for d, a in layers(block).items() if any(a)} == expected
    return u, v, h


def square(f):
    """Rotate a binary word, then remove the two pairs touching the hole."""
    n = len(f)
    assert not f[0] and set(f[1:]) == {-1, 1} and f[1:] == f[:0:-1]
    b = sum((x < 0) << i for i, x in enumerate(f))
    mask = (1 << n)-1
    out = [n-1]
    for t in range(1, n):
        shift = (b >> t) | ((b << (n-t)) & mask)
        out.append(n-2-2*((b ^ shift).bit_count()-2*(f[t] < 0)))
    for d in (1, 2, n//3, n//2):
        assert out[d] == sum(x*f[(d-i) % n] for i, x in enumerate(f))
    return out


def roots(u, v, h):
    signed = {tuple(x+s*y+t*z for x, y, z in zip(u, v, h))
              for s, t in product((1, -1), repeat=2)}
    assert len(signed) == 4
    f = tuple(map(sum, zip(u, v, h)))
    w = square(f)
    assert all(square(g) == w for g in signed)
    n = len(f)
    parts = layers(f)
    blocks, graph = join(n, parts)
    assert len(blocks) == 3 and graph["count"] == 4
    # Each nonzero spectral order has two signs. Test all choices, without edges.
    active = [v for v in parts.values() if any(v)]
    assert len(active) == 5
    brute = set()
    for signs in product((1, -1), repeat=4):
        a = [z[0]+sum(s*x for s, x in zip(signs, z[1:])) for z in zip(*active)]
        if all(x % n == 0 for x in a):
            brute.add(tuple(x//n for x in a))
    assert len(brute) == 4 and all(g in signed or tuple(-x for x in g) in signed for g in brute)
    return f, w


def three_shift(p, q, h):
    n = len(h)
    d = q*pow(q, -1, p*p)
    counts = []
    for j in (d, 2*d):
        c = Counter(x*h[(i+j) % n] for i, x in enumerate(h))
        assert c[1]+c[-1] == (p*p-2*p+2)*(q-1)
        counts.append(c)
    witness = {}
    for sign in (1, -1):
        diff, two = counts[0][-sign], counts[1][-1]
        assert two <= 2*diff+(p-1)*(q-1)
        fir = [x+sign*h[(i-d) % n]+h[(i-2*d) % n] for i, x in enumerate(h)]
        # Convolution by q*delta - J in the second coordinate.
        totals = [sum(fir[x::p*p]) for x in range(p*p)]
        norm = sum((q*x-totals[i % (p*p)])**2 for i, x in enumerate(fir))
        assert norm == q*q*(3*(p*p-p+1)*(q-1)+6*(p*p-2*p+2)*(q-1)-8*diff-4*two)
        limit = (2*n-1)*3*q*(q-1)
        if norm <= limit:
            assert 16*diff > (3*p*p-19*p+19)*(q-1)
        witness[str(sign)] = dict(count=diff, norm=norm, limit=limit)
    return witness


def sample(p, q, mixed):
    n = p*p*q
    u, v, h = build(p, q, mixed)
    f, w = roots(u, v, h)
    energy = {d: sum(sum(f[i::d])**2 for i in range(d)) for d in divisors(n)}
    assert all(e == sum(w[::d]) for d, e in energy.items())
    assert energy == {1: 0, p: p*p*(p-1), q: p*p*(q-1), p*p: (p-1)*(p+q*q),
                      p*q: p*p*(p-1)+p*(q-1), n: n-1}
    passed = all(e <= 2*n-d-1 for d, e in energy.items())
    assert passed == (p < 2*q and q < 2*p)
    witness = three_shift(p, q, h)
    if passed and not mixed:
        assert witness["1"]["count"] <= (p+2)*(q-1)
        assert witness["1"]["norm"] > witness["1"]["limit"]
    sums = [(x, isqrt(2*n-1-x*x)) for x in range(isqrt(n-1)+1)
            if isqrt(2*n-1-x*x)**2 == 2*n-1-x*x]
    return dict(p=p, q=q, n=n, mixed=mixed, roots=4, energy=energy,
                passes=passed, shifts=witness, two_squares=sums,
                tail_sha256=sha256(bytes(x+1 for x in f)).hexdigest())


def matrix_count(p, cols):
    """Audit the balancing argument by row enumeration and column expansion."""
    m = cols//2
    buckets = Counter()
    for rows in product(list(combinations(range(cols), m)), repeat=p):
        buckets[tuple(sum(j in row for row in rows) for j in range(cols))] += 1
    target = (p//2+1,)*m+(p//2,)*m
    terms = Counter({(0,)*p: 1})
    for k in target:
        nxt = Counter()
        for r, count in terms.items():
            for idx in combinations(range(p), k):
                nxt[tuple(x+(j in idx) for j, x in enumerate(r))] += count
        terms = nxt
    result = terms[(m,)*p]
    assert result == buckets[target] == max(buckets.values())
    assert result*(p+1)**cols >= comb(cols, m)**p
    return dict(p=p, cols=cols, count=result)


def solve():
    files = ("four_roots.py", "short_chains.py", "twin_completion.py")
    cases = [(5, 13, False), (13, 5, False), (13, 17, False), (13, 17, True),
             (17, 13, False), (29, 17, False)]
    return dict(source_sha256={s: sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
                               for s in files}, patterns=patterns(),
                matrices=[matrix_count(*x) for x in ((3, 4), (5, 4), (3, 6))],
                samples=[sample(*x) for x in cases])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    result = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
    print(result["matrices"])
    for s in result["samples"]:
        print(s["n"], s["mixed"], s["passes"], s["shifts"]["1"], s["two_squares"])
