"""Exact audits for prime-power compression and the nine-term obstruction."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
import json
from math import isqrt
from pathlib import Path


def convolution(x, y):
    n = len(x)
    assert len(y) == n
    out = [0] * (2*n)
    for i, s in enumerate(x):
        if s:
            for j, t in enumerate(y):
                out[i+j] += s*t
    return tuple(a+b for a, b in zip(out[:n], out[n:]))


def norm(x):
    return sum(z*z for z in x)


def width(p):
    return 1 if p % 4 == 1 else 2


def bound(p, a):
    d = width(p)
    return (a+d)//(4*d)


def optimal(p, a):
    d = width(p)
    u = bound(p, a)
    colors = [0]*(a-2*d*u)
    for i in range(1, u+1):
        colors += [i]*d + [0]*d
    return tuple(colors)


def partitions(p, a):
    """Restricted growth strings on mandatory blocks, counted without labels."""
    d = width(p)
    sizes = [1]*(a % d) + [d]*(a//d)

    def extend(k, word):
        if k == len(sizes):
            yield word
            return
        for label in range(max(word, default=-1)+2):
            yield from extend(k+1, word+(label,)*sizes[k])

    yield from extend(0, ())


def construct(p, colors):
    f = [0]
    mid = p//2
    for i in range(1, p**len(colors)):
        first, value = None, 1
        for label in colors:
            i, digit = divmod(i+mid, p)
            digit -= mid
            if first is None and digit:
                first = label
            if first == label and abs(digit) > (p-1)//4:
                value = -value
        f.append(value)
    return tuple(f)


def minimum(p, colors, t):
    remaining = Counter(colors[t:])
    a = len(colors)
    cost = {c: p**(a-t-remaining[c]) for c in set(colors)}
    total = sum((p-1)*p**(t-j-1)*cost[colors[j]]**2 for j in range(t))
    if p**(a-t) % 4 == 3:
        total += 4*cost[colors[t]]**2
    return total, cost


def shell(i, p):
    assert i > 0
    j = 0
    while not i % p:
        j += 1
        i //= p
    return j


def compress(f, p, colors, sharp=False):
    """Fold the actual array, testing every residue class and its children."""
    n, a = len(f), len(colors)
    assert n == p**a and f[0] == 0 and f[1:] == f[:0:-1]
    assert all(abs(x) == 1 for x in f[1:])
    levels, child = [], None
    for t in range(a, -1, -1):
        size = p**t
        sums = f if child is None else tuple(sum(child[i::size]) for i in range(size))
        low, cost = minimum(p, colors, t)
        energy = norm(sums)
        assert energy >= low and (not sharp or energy == low)
        assert (sums[0] - (n//size-1)) % 4 == 0
        if t < a:
            assert sums[0] % cost[colors[t]] == 0
            if t and sums[0]:
                assert colors[t-1] == colors[t]
            if sharp:
                assert bool(sums[0]) == (n//size % 4 == 3)
        for i in range(1, size):
            c = colors[shell(i, p)]
            assert sums[i] % 2 and sums[i] % cost[c] == 0
            if sharp:
                assert abs(sums[i]) == cost[c]
            if child is not None:
                varies = len(set(child[i::size])) > 1
                assert not varies or c == colors[t]
                if sharp:
                    assert varies == (c == colors[t])
        levels.append(energy)
        child = sums
    return levels[::-1]


def feasible(p, a, levels):
    return all(e <= 2*p**a-p**t-1 for t, e in enumerate(levels))


def scan(p, a):
    hist = Counter()
    checked = 0
    for colors in partitions(p, a):
        f = construct(p, colors)
        levels = compress(f, p, colors, sharp=True)
        checked += 1
        if feasible(p, a, levels):
            hist[len(set(colors))-1] += 1
    assert max(hist) == bound(p, a)
    return dict(p=p, a=a, partitions=checked, passing_by_exponent=sorted(hist.items()))


def key(f):
    bits = sum((x < 0) << i for i, x in enumerate(f[1:len(f)//2+1]))
    return tuple(sorted((bits, bits ^ ((1 << (len(f)//2))-1))))


def direct_table(p, a):
    n = p**a
    groups = defaultdict(list)
    for rest in product((-1, 1), repeat=n//2-1):
        half = (1,)+rest
        f = (0,)+half+half[::-1]
        groups[convolution(f, f)].append(f)
    hist, passing, multiple = Counter(), Counter(), []
    for w, fs in groups.items():
        hist[len(fs)] += 1
        levels = [sum(w[::p**t]) for t in range(a+1)]
        if feasible(p, a, levels):
            passing[len(fs)] += 1
            assert len(fs) <= 2**bound(p, a)
        if len(fs) > 1:
            multiple.append(dict(energy=levels, roots=len(fs)))
        for f in fs:
            assert levels == [sum(sum(f[i::d])**2 for i in range(d))
                              for d in (p**t for t in range(a+1))]

    # The integer partition has already been made without the root solver.
    from prime_fibers import from_square, sign_graph
    for w, fs in groups.items():
        expected = {key(f) for f in fs}
        assert len(expected) == len(fs) and from_square(w, p, a) == expected
        for f in fs:
            assert sign_graph(list(f), p, a)[0] == expected
    ans = dict(n=n, directions=sum(map(len, groups.values())), targets=len(groups),
               sizes=sorted(hist.items()), passing_sizes=sorted(passing.items()),
               ambiguous=multiple)
    if n == 25:
        fronts = Counter()
        for half in product((-1, 1), repeat=n//2):
            x = (1,)+half+half[::-1]
            fronts[convolution(x, x)] += 1
        counts = []
        for w, fs in groups.items():
            if len(fs) < 2:
                continue
            target = tuple(2*((2*n-1)*(i == 0)-v) for i, v in enumerate(w))
            counts.append(sum(count*fronts[tuple(x-y for x, y in zip(target, corr))]
                              for corr, count in fronts.items()))
        assert counts == [0, 0]
        ans.update(normalized_even_fronts=sum(fronts.values()),
                   ordered_front_pairs=sum(fronts.values())**2, matches=counts)
    return ans


def compare(p, a, f, colors, sharp):
    from prime_fibers import from_square, sign_graph
    w = convolution(f, f)
    levels = compress(f, p, colors, sharp)
    assert levels == [sum(w[::p**t]) for t in range(a+1)] and feasible(p, a, levels)
    roots, graph = sign_graph(list(f), p, a)
    assert graph["components"] == [[j+1 for j, x in enumerate(colors) if x == c]
                                   for c in sorted(set(colors))]
    assert roots == from_square(w, p, a) and key(f) in roots
    assert len(roots) == (2**bound(p, a) if sharp else 1)
    return dict(p=p, a=a, n=len(f), colors=colors, energy=levels, roots=len(roots),
                row_sha256=sha256(bytes(x+1 for x in f)).hexdigest())


def classical(q, p, a):
    from twin_completion import turyn
    front, tail, _, _ = turyn(q)
    n = p**a
    assert len(front) == n and q == 2*n-1
    c, d = [1]+tail[1:], [1]+[-x for x in tail[1:]]
    # Independently test the four ordinary sign rows by Hamming distances.
    rows = (front, front, c, d)
    assert all(set(x) <= {-1, 1} for x in rows)
    masks = [sum((v < 0) << i for i, v in enumerate(x)) for x in rows]
    for t in range(n):
        distance = sum((b ^ ((b >> t) | ((b % (1 << t)) << (n-t)))).bit_count()
                       for b in masks)
        assert distance == 2*n*(t != 0)
    return dict(q=q, shifts=n, sums=list(map(sum, rows)),
                **compare(p, a, tuple(tail), (0,)*a, False))


def nine():
    v = (0, 1, 1, -1, -1, -1, -1, 1, 1)
    x = (2, 2, 0, -1, -2, -2, -1, 0, 2)
    variants = {}
    for sign, unit in product((-1, 1), (1, 2, 4)):
        w = tuple(sign*v[unit*i % 9] for i in range(9))
        z = tuple(x[unit*i % 9] for i in range(9))
        assert norm(convolution(w, z)) == 486 > 18*norm(z) == 396
        variants[w] = z
    assert set(variants) == {(0,)+h+h[::-1] for h in product((-1, 1), repeat=4) if sum(h) == 0}
    # At n=729 lift to the full cyclic group and check both convolutions.
    p, a, rep = 3, 6, 9
    f = construct(p, optimal(p, a))
    h = tuple(fi if i and shell(i, p) in (2, 3) else 0 for i, fi in enumerate(f))
    g = tuple(fi-2*hi for fi, hi in zip(f, h))
    assert f != g and convolution(f, f) == convolution(g, g)
    short = h[::rep][:9]
    assert short in variants and h[::rep] == short*rep
    z = tuple(0 if i % rep else variants[short][(i//rep) % 9] for i in range(len(f)))
    hz = convolution(h, z)
    assert norm(hz) == 486*rep**3 and norm(z) == 22*rep
    assert norm(hz) > (2*len(f)-1)*norm(z)
    return dict(variants=len(variants), v=v, x=x, vx=convolution(v, x),
                norm_x=norm(x), norm_vx=norm(convolution(v, x)),
                at_729=dict(norm_hz=norm(hz), upper=(2*len(f)-1)*norm(z)))


def sum_filter(p, a):
    n = p**a
    candidates = {}
    for t in range(0, isqrt(2*n-1)+1, p**width(p)):
        if t % 4 != (n-1) % 4:
            continue
        s = 2*n-1-t*t
        assert not any(isqrt(s-x*x)**2 == s-x*x for x in range(isqrt(s)+1))
        candidates[str(t)] = s
    return dict(n=n, excluded_remainders=candidates)


def solve():
    scans = [scan(p, a) for p, stop in ((3, 9), (5, 5), (7, 4), (11, 3), (13, 3))
             for a in range(1, stop+1)]
    formula_cases = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        for a in range(1, 81):
            colors = optimal(p, a)
            assert len(colors) == a and len(set(colors))-1 == bound(p, a)
            if width(p) == 2:
                assert all(colors[j] == colors[j-1] for j in range(a-1, 0, -2))
            levels = [minimum(p, colors, t)[0] for t in range(a+1)]
            assert feasible(p, a, levels)
            formula_cases += len(levels)
    optima = []
    for p, a in ((3, 1), (3, 5), (3, 6), (3, 7), (5, 3), (5, 4), (7, 3), (13, 3)):
        colors = optimal(p, a)
        optima.append(compare(p, a, construct(p, colors), colors, True))
    names = ("shell_energy.py", "prime_fibers.py", "prime_rigidity.py", "twin_completion.py",
             "reflection_pair.py", "colour_lift.py", "moment_orbits.py")
    return dict(source_sha256={s: sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
                               for s in names},
                partitions=sum(s["partitions"] for s in scans), scans=scans,
                optimum_formula_layers=formula_cases, optima=optima, witness=nine(),
                direct=[direct_table(p, a) for p, a in ((3, 2), (5, 2), (3, 3))],
                sum_filters=[sum_filter(p, a) for p, a in ((5, 3), (3, 6), (13, 3), (17, 3))],
                classical=[classical(q, p, a) for q, p, a in ((49, 5, 2), (53, 3, 3), (4373, 3, 7))])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    data = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf8")
    print(data["partitions"], data["optimum_formula_layers"], data["witness"])
    for group in ("direct", "sum_filters", "classical"):
        print(group, data[group])
