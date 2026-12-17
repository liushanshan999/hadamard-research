"""Two-prime ambiguity for arbitrary ordered fronts, using integer arithmetic."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
import json
from pathlib import Path


def conv(a, b):
    n = len(a)
    return tuple(sum(a[j]*b[(t-j) % n] for j in range(n)) for t in range(n))


def norm(a):
    return sum(x*x for x in a)


def packed_corr(mask, n):
    low = (1 << n)-1
    return tuple(n-2*(mask ^ (((mask << j) & low) | (mask >> (n-j)))).bit_count()
                 for j in range(n//2+1))


def expand(mask, n):
    return tuple(1-2*((mask >> i) & 1) for i in range(n))


def rows(n):
    """C at coordinate 1 is positive, removing exactly the tail exchange."""
    pairs = [(1 << i) | (1 << (n-i)) for i in range(2, n//2+1)]
    for bits in product((0, 1), repeat=len(pairs)):
        c = sum(k*m for k, m in zip(bits, pairs))
        yield c, c ^ ((1 << n)-2)


def full_table(r, p):
    n = r*p
    table = defaultdict(list)
    for c, d in rows(n):
        cc, dd = packed_corr(c, n), packed_corr(d, n)
        table[tuple((x+y)//2 for x, y in zip(cc[1:], dd[1:]))].append(c)
    hist = Counter(map(len, table.values()))
    assert set(hist) == {1, 2}
    survivors = set()
    rejected = Counter()
    for key, cs in table.items():
        if len(cs) < 2:
            continue
        f = (0, *expand(cs[0], n)[1:])
        g = (0, *expand(cs[1], n)[1:])
        w = conv(f, f)
        assert conv(g, g) == w and key == w[1:n//2+1]
        bad = [m for m in (r, p) if sum(w[::m]) > 2*n-m-1]
        if bad:
            rejected[tuple(bad)] += 1
        else:
            survivors.add(w)
    return survivors, dict(directions=sum(k*v for k, v in hist.items()),
                           distinct_squares=len(table), sizes=sorted(hist.items()),
                           compression_rejections=sorted(rejected.items()),
                           passing_double_targets=len(survivors))


def rectangles(r, p):
    """Choose positive x rows freely, then reflect and test all column sums."""
    choices = [(0, *t) for t in product((-1, 1), repeat=p-1) if not sum(t)]
    for first in product(choices, repeat=r//2):
        grid = ((0,)*p, *first, *((0, *t[:0:-1]) for t in first[::-1]))
        if any(map(sum, zip(*grid))):
            continue
        yield tuple(grid[i % r][i % p] for i in range(r*p))


def rectangle_audit(r, p):
    n = r*p
    axis = tuple(int(i % r == 0)-int(i % p == 0) for i in range(n))
    found = Counter()
    gaps = Counter()
    last = []
    for h in rectangles(r, p):
        assert h[1:] == h[:0:-1] and not any(conv(h, axis))
        f = tuple(a+x for a, x in zip(axis, h))
        g = tuple(a-x for a, x in zip(axis, h))
        w = conv(f, f)
        assert w == conv(g, g) and sum(w) == (p-r)**2
        assert sum(w[::r]) == (p-1)**2+r-1
        assert sum(w[::p]) == (r-1)**2+p-1
        found[w] += 1
        if n == 35:
            h2 = conv(h, h)
            h3 = conv(h2, h)
            h4 = conv(h2, h2)
            assert h4 == conv(h, h3)
            gap = norm(h4)-69*norm(h3)
            gaps[gap] += 1
            if gap <= 0:
                t = next(t for t in (7, 14) if w[t] == 9)
                assert w[2*t] == -15
                assert -2*w[t]+4*w[2*t] == -78 < -2*n
                last.append(dict(h="".join("0" if not x else "+" if x > 0 else "-" for x in h),
                                 t=t, w_t=w[t], w_2t=w[2*t]))
    assert set(found.values()) == {2}
    direct, info = full_table(r, p)
    assert set(found) == direct
    if n == 35:
        assert sum(gaps.values()) == 88 and len(last) == 4
        cycle_values = []
        for x in product((-1, 1), repeat=5):
            v = conv(x, (x[0], *x[:0:-1]))
            cycle_values.append(v[1]-2*v[2])
        assert min(cycle_values) == -5
        info.update(gaps=sorted(gaps.items()), final_four=last,
                    cycle_minimum=min(cycle_values), excluded_all_double=True)
    return direct, dict(n=n, balanced_tables=sum(found.values()), **info)


def exhaustive_15(targets):
    n = 15
    by_corr = defaultdict(list)
    for mask in range(0, 1 << n, 2):
        by_corr[packed_corr(mask, n)].append(mask)
    counts = Counter()
    for w in targets:
        for x, aa in by_corr.items():
            other = tuple(58*(not i)-2*w[i]-v for i, v in enumerate(x))
            bb = by_corr.get(other)
            if bb:
                key = (abs(n-2*aa[0].bit_count()), abs(n-2*bb[0].bit_count()))
                counts[key] += len(aa)*len(bb)
    assert sum(counts.values()) == 2250
    return dict(normalized_ordered_pairs=2**28, correlation_types=len(by_corr),
                double_fronts=sum(counts.values()), by_absolute_sums=sorted(counts.items()))


def example_15():
    from reflection_pair import gram_check, recover, row
    from short_chains import from_target
    a, b = (list(expand(mask, 15)) for mask in (102, 2522))
    assert [sum(a), sum(b)] == [7, 1]
    options, _, exact = recover(a, b)
    aa, bb = (conv(x, x[:1]+x[:0:-1]) for x in (a, b))
    w = tuple(29*(i == 0)-(aa[i]+bb[i])//2 for i in range(15))
    roots, _ = from_target(w, front=True)
    assert roots == exact == {(26, 101), (46, 81)}
    examples = []
    for c, d in sorted(exact):
        four = [a, b, row(c, 15), row(d, 15)]
        assert all(sum(sum(x[j]*x[(j+t) % 15] for j in range(15)) for x in four)
                   == 60*(t == 0) for t in range(15))
        checked = gram_check(four)
        assert checked == 1770
        examples.append(dict(tail_codes=[c, d], gram_pairs=checked,
                             rows=["".join("+" if s > 0 else "-" for s in x) for x in four]))
    return dict(masks=[102, 2522], mod16=sorted(options), exact=examples)


def solve():
    files = ("semiprime_fronts.py", "short_chains.py", "twin_glue.py", "twin_completion.py",
             "reflection_pair.py", "colour_lift.py", "moment_orbits.py")
    targets, small = rectangle_audit(3, 5)
    _, large = rectangle_audit(5, 7)
    return dict(source_sha256={s: sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
                               for s in files}, length15=small, length35=large,
                all_fronts_15=exhaustive_15(targets), positive=example_15())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    result = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
    print(result["all_fronts_15"], result["length35"])
