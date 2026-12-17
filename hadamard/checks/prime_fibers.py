"""All symmetric punctured sign roots on prime powers, independent of a front."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
import json
from math import isqrt
from pathlib import Path
from random import Random

from prime_rigidity import local_root
from reflection_pair import direct_correlations, prime, row
from twin_completion import layers, pair, projection, turyn


def shell(i, p):
    assert i != 0
    j = 1
    while i % p == 0:
        i //= p
        j += 1
    return j


def sign_graph(f, p, a):
    n = p**a
    assert prime(p) and p > 2 and len(f) == n and f[0] == 0
    assert f[1:] == f[:0:-1] and all(abs(x) == 1 for x in f[1:])
    edges, centers, cross = set(), [], []
    for j in range(1, a):
        c = sum(f[::p**j])
        centers.append(c)
        if c:
            edges.add((j, j+1))
    for k in range(2, a+1):
        higher = projection(f, p**k)
        lower = projection(f, p**(k-1))
        for i in range(1, p**(k-1)):
            if any(p*x != lower[i] for x in higher[i::p**(k-1)]):
                edge = (shell(i, p), k)
                edges.add(edge)
                cross.append(edge)
    groups = [{j} for j in range(1, a+1)]
    for j, k in sorted(edges):
        joined = set().union(*(g for g in groups if j in g or k in g))
        groups = [g for g in groups if not g & joined]+[joined]
    parts = sorted(sorted(g) for g in groups)
    assert len(parts) <= (a if p % 4 == 1 else (a+1)//2)
    index = {j: t for t, group in enumerate(parts) for j in group}
    values = [index[shell(i, p)] for i in range(1, n)]
    roots = set()
    for signs in product((1, -1), repeat=len(parts)-1):
        g = [0]+[x*(1, *signs)[t] for x, t in zip(f[1:], values)]
        roots.add(pair(g))
    assert len(roots) == 2**(len(parts)-1)
    return roots, {"components": parts, "central_sums": centers,
                   "variation_edges": sorted(set(cross)), "count": len(roots)}


def from_square(w, p, a):
    """Compute using W only: Newton roots and all layer directions, not shell edges."""
    n = p**a
    if sum(w) < 0 or isqrt(sum(w))**2 != sum(w):
        return set()
    parts = []
    for j in range(1, a+1):
        d = p**j
        v, _ = local_root(w, p, d)
        if v is None:
            return set()
        z = v+[0]*(n-len(v))
        parts.append(layers(z)[d])
    out = set()
    for s in product((1, -1), repeat=a-1):
        nums = [xs[0]+sum(sign*x for sign, x in zip(s, xs[1:])) for xs in zip(*parts)]
        diff = [x-nums[0] for x in nums]
        if any(abs(x) != n for x in diff[1:]):
            continue
        f = [x//n for x in diff]
        if f[1:] == f[:0:-1] and direct_correlations(f) == list(w):
            out.add(pair(f))
    return out


def exhaustive(p, a):
    n = p**a
    squares = defaultdict(list)
    for bits in range(1 << (n//2-1)):
        f = [0]+row(bits, n)[1:]
        squares[tuple(direct_correlations(f))].append(f)
    sizes = Counter()
    for w, tails in squares.items():
        roots = {pair(f) for f in tails}
        assert roots == from_square(w, p, a)
        for f in tails:
            assert roots == sign_graph(f, p, a)[0]
        sizes[len(roots)] += 1
    return {"p": p, "a": a, "n": n, "directions": 1 << (n//2-1),
            "distinct_squares": len(squares), "fiber_sizes": sorted(sizes.items())}


def extremal(p, a):
    lengths = [1]*a if p % 4 == 1 else [1]*(a % 2)+[2]*(a//2)
    f, step = [0]*(p**a), 1
    for length in lengths:
        d = p**length
        for i in range(step, len(f), step):
            x = (i//step) % d
            if x:
                assert not f[i]
                f[i] = 1 if min(x, d-x) <= (d-1)//4 else -1
        step *= d
    return f


def check(f, p, a, kind):
    roots, data = sign_graph(f, p, a)
    w = direct_correlations(f)
    assert roots == from_square(w, p, a)
    if kind == "extremal":
        assert len(roots) == 2**((a if p % 4 == 1 else (a+1)//2)-1)
    if kind == "nonadjacent":
        assert data["components"] == [[1, 3], [2]] and not any(data["central_sums"])
    return {"n": len(f), "p": p, "a": a, "kind": kind,
            "root_sha256": sha256(bytes(x+1 for x in f)).hexdigest(), **data}


def solve():
    names = ("prime_fibers.py", "prime_rigidity.py", "twin_completion.py",
             "reflection_pair.py", "colour_lift.py", "moment_orbits.py")
    cases = [check(extremal(p, a), p, a, "extremal")
             for p, a in ((3, 3), (3, 4), (3, 5), (3, 6), (5, 3), (5, 4), (7, 3))]
    f = extremal(5, 3)
    for i in range(1, 125):
        if i % 5 and (i if i % 5 <= 2 else 125-i) < 25:
            f[i] *= -1
    cases.append(check(f, 5, 3, "nonadjacent"))
    for q, p, a in ((49, 5, 2), (53, 3, 3), (4373, 3, 7)):
        front, f, _, _ = turyn(q)
        w = direct_correlations(f)
        assert all(x+y == q*(i == 0) for i, (x, y) in enumerate(zip(w, direct_correlations(front))))
        cases.append(check(f, p, a, "classical"))
        assert cases[-1]["count"] == 1
    rng = Random(863)
    for p, a in ((3, 4), (3, 5), (5, 3), (7, 2)):
        for _ in range(16):
            n = p**a
            f = [0]+row(rng.getrandbits(n//2), n)[1:]
            check(f, p, a, "sample")
    return {"source_sha256": {s: sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
                              for s in names},
            "complete_tables": [exhaustive(p, a) for p, a in ((3, 2), (5, 2), (3, 3))],
            "samples": {"seed": 863, "count": 64}, "examples": cases}


if __name__ == "__main__":
    assert __debug__
    data = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8")
    print(data["complete_tables"])
    for item in data["examples"]:
        print(item["n"], item["kind"], item["count"], item["components"])
