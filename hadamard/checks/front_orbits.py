"""Binary front autocorrelations, doubling cycles and twin tails at odd length."""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import isqrt
from pathlib import Path
from random import Random


def rotate(x, t, p):
    return (x >> (p-t)) | ((x & ((1 << (p-t))-1)) << t)


def parity_product(x, y, p):
    z = 0
    while y:
        bit = y & -y
        z ^= rotate(x, bit.bit_length()-1, p)
        y ^= bit
    return z


def reverse(x, p):
    return sum(((x >> i) & 1) << (-i % p) for i in range(p))


def binary_norm(x, p):
    return parity_product(x, reverse(x, p), p)


def rank(x, p):
    pivots = {}
    for i in range(p):
        v = rotate(x, i, p)
        while v:
            j = v.bit_length()-1
            if j not in pivots:
                pivots[j] = v
                break
            v ^= pivots[j]
    return len(pivots)


def corr(x, p):
    return tuple(p-2*(x ^ rotate(x, t, p)).bit_count() for t in range(p//2+1))


def cycles(n):
    left = set(range(1, n//2+1))
    while left:
        i = min(left)
        orbit = []
        while i in left:
            left.remove(i)
            orbit.append(i)
            i = min(2*i, n-2*i)
        assert i == orbit[0]
        yield orbit


def candidates(w, n):
    """W[1..n//2] is the target square. The first cycle fixes the global sign."""
    delta = [v-(n-2) for v in w]
    if any(v % 4 for v in delta):
        return set()
    masks = [0]
    for k, orbit in enumerate(cycles(n)):
        bit = base = flip = 0
        for i in orbit[1:]+orbit[:1]:
            bit ^= (delta[i-1]//4) & 1
            pair = (1 << i) | (1 << (n-i))
            base |= bit*pair
            flip |= pair
        if bit:
            return set()
        masks = [m | b for m in masks for b in ((base, base ^ flip) if k else (base,))]
    return {(c, c ^ ((1 << n)-2)) for c in masks}


def target(a, b, n):
    return [-(x+y)//2 for x, y in zip(corr(a, n)[1:], corr(b, n)[1:])]


def tail(a, b, p):
    hits = candidates(target(a, b, p), p)
    assert len(hits) <= 1
    return next(iter(hits), None)


def complete_counts(n):
    counts = Counter(binary_norm(x, n) for x in range(1 << n) if x.bit_count() % 2 == 0)
    lengths = list(map(len, cycles(n)))
    prediction = 1
    for length in lengths:
        q = 1 << length
        prediction *= q**3 + q**2 - q
    assert prediction == sum(x*x for x in counts.values())
    table = {}
    for half in product((0, 1), repeat=n//2-1):
        c = sum(bit*((1 << i) | (1 << (n-i))) for i, bit in enumerate(half, 2))
        d = c ^ ((1 << n)-2)
        w = tuple((x+y)//2 % 8 for x, y in zip(corr(c, n)[1:], corr(d, n)[1:]))
        table.setdefault(w, set()).add((c, d))
    for w in product(((n-2) % 4, (n-2) % 4+4), repeat=n//2):
        actual = candidates(w, n)
        assert actual == table.get(w, set())
        assert not actual or len(actual) == 2**(len(lengths)-1)
        # Each congruence sums both members of a reflection pair.
        compressed = all(sum(w[i-1]-(n-2) for i in range(m, n//2+1, m)) % 8 == 0
                         for m in range(1, n) if n % m == 0)
        assert not actual or compressed
        if len(lengths) == sum(n % m == 0 for m in range(1, n)):
            assert compressed == bool(actual)
    return dict(n=n, lengths=lengths, norm_matches=prediction, even_words=1 << (n-1),
                target_signatures=1 << (n//2), solvable_signatures=len(table))


def split_example():
    n, a, b = 17, 1415, 1023
    assert a.bit_count() == 6 and b.bit_count() == 10
    assert binary_norm(a, n) == binary_norm(b, n)
    w = target(a, b, n)
    assert n-1+2*sum(w) == 16 and not candidates(w, n)
    e = [(v-(n-2))//4 for v in w]
    sums = [sum(e[i-1] for i in orbit) for orbit in cycles(n)]
    assert len(sums) == 2 and all(s % 2 for s in sums)
    return dict(n=n, masks=[a, b], E=e, orbit_sums=sums)


def small():
    p = 7
    even = [x for x in range(1 << p) if x.bit_count() % 2 == 0]
    counts = Counter(binary_norm(x, p) for x in even)
    q = 1 << (p//2)
    assert counts[0] == 2*q-1 and sorted(counts.values()) == [q-1]*(q-1)+[2*q-1]
    cands = []
    for bits in product((0, 1), repeat=p//2-1):
        c = sum(bit*((1 << i) | (1 << (p-i))) for i, bit in enumerate(bits, 2))
        d = c ^ ((1 << p)-2)
        cands.append(((c, d), tuple(x+y for x, y in zip(corr(c, p), corr(d, p)))))
    hits = exact = 0
    for a, b in product(even, repeat=2):
        target = tuple(4*p*(i == 0)-x-y
                       for i, (x, y) in enumerate(zip(corr(a, p), corr(b, p))))
        direct = [cd for cd, sums in cands if all((x-y) % 16 == 0 for x, y in zip(target, sums))]
        expected = (binary_norm(a, p) == binary_norm(b, p) and
                    (4*p-2-(p-2*a.bit_count())**2-(p-2*b.bit_count())**2-2*(p-1)**2) % 32 == 0)
        got = tail(a, b, p)
        assert direct == ([got] if got else []) and bool(got) == expected
        hits += bool(got)
        exact += any(sums == target for _, sums in cands)
    return dict(p=p, pairs=len(even)**2, norm_matches=sum(x*x for x in counts.values()),
                mod16=hits, exact=exact)


def signed(mask, p):
    return [1-2*((mask >> i) & 1) for i in range(p)]


def audit(p, a, b):
    from reflection_pair import gram_check, recover
    from prime_fibers import from_square
    from twin_prime_test import corr as ordinary
    c, d = tail(a, b, p)
    rows = [signed(x, p) for x in (a, b, c, d)]
    sums = list(map(sum, rows))
    assert sum(x*x for x in sums) == 4*p and not (a.bit_count() % 2 or b.bit_count() % 2)
    assert c ^ d == (1 << p)-2 and (c | d) & 1 == 0
    assert binary_norm(a, p) == binary_norm(b, p)
    zero = binary_norm(a, p) == 0
    assert rank(a, p) == rank(b, p) == (p//2 if zero else p-1)
    if zero:
        assert a.bit_count() % 4 == b.bit_count() % 4 == 0
        assert parity_product(a, reverse(b, p), p) == 0
    corrs = [ordinary(x) for x in rows]
    residual = [sum(col)-4*p*(i == 0) for i, col in enumerate(zip(*corrs))]
    assert all(x % 16 == 0 for x in residual) and sum(residual) == 0
    bad = sum(x != 0 for x in residual[1:p//2+1])
    candidates, _, exact = recover(*rows[:2])
    code = tuple(sorted((x >> 1) & ((1 << (p//2))-1) for x in (c, d)))
    assert candidates == {code} and exact == (set() if bad else {code})
    w = [(2*p-1)*(i == 0)-(x+y)//2 for i, (x, y) in enumerate(zip(*corrs[:2]))]
    assert from_square(w, p, 1) == exact
    info = dict(p=p, negative_masks_hex=list(map(hex, (a, b, c, d))), sums=sums,
                zero_norm=zero, binary_rank=rank(a, p), failed_shift_pairs=bad,
                max_absolute_residual=max(map(abs, residual)), exact=len(exact))
    if not bad:
        info["gram_pairs"] = gram_check(rows)
    return info


def weights(p):
    out = {}
    for i in range(0, p, 2):
        for j in range(i, p, 2):
            x, y = abs(p-2*i), abs(p-2*j)
            s = (4*p-2-x*x-y*y)//2
            if s >= 0 and isqrt(s)**2 == s and isqrt(s) % 4 == 2:
                out[i, j] = (*sorted((x, y)), isqrt(s))
    return out


def witnesses(p, zero):
    rng = Random(p+zero)
    wanted = {k: t for k, t in weights(p).items() if not zero or all(w % 4 == 0 for w in k)}
    assert len(wanted) == (5 if zero else 10)
    mask = (1 << p)-1
    if zero:
        e = mask ^ sum(1 << i for i in {x*x % p for x in range(1, p)})
        assert binary_norm(e, p) == 0 and rank(e, p) == p//2
        pools = {w: [] for pair in wanted for w in pair}
        # The span of these shifts is a single field ideal. Sample it by byte tables.
        tables = []
        for offset in range(0, p//2, 8):
            table = [0]
            for i in range(offset, min(offset+8, p//2)):
                step = rotate(e, i, p)
                table += [x ^ step for x in table]
            tables.append(table)
        for _ in range(20000):
            bits = rng.getrandbits(p//2)
            x = 0
            for table in tables:
                x ^= table[bits & 255]
                bits >>= 8
            if x.bit_count() in pools:
                pools[x.bit_count()].append(x)
        assert all(pools.values())
    found = {}
    for trial in range(1, 2000001):
        if zero:
            i, j = rng.choice(list(wanted))
            a, b = rng.choice(pools[i]), rng.choice(pools[j])
        else:
            x = rng.getrandbits(p)
            if x.bit_count() % 2:
                x ^= mask
            y = x ^ rotate(x, 3, p)
            a, b = y ^ rotate(x, 1, p), y ^ rotate(x, 2, p)
        key = tuple(sorted((a.bit_count(), b.bit_count())))
        if key not in wanted or key in found:
            continue
        c, d = tail(a, b, p)
        if abs(p-1-2*c.bit_count()) != wanted[key][2]:
            continue
        if not zero and not binary_norm(a, p):
            continue
        test = audit(p, a, b)
        assert test["zero_norm"] == zero
        found[key] = dict(abs_triple=wanted[key], trial=trial, **test)
        if len(found) == len(wanted):
            break
    assert found.keys() == wanted.keys()
    return sorted(found.values(), key=lambda x: x["abs_triple"])


def solve():
    for p in (7, 23, 863):
        assert all(p % d for d in range(2, isqrt(p)+1))
        assert len({pow(2, j, p) for j in range(p//2)}) == p//2 and pow(2, p//2, p) == 1
    positive = audit(23, int("01011000110110010011011"[::-1], 2),
                     int("00110111101101001111111"[::-1], 2))
    assert positive["gram_pairs"] == 4186
    files = ("front_orbits.py", "reflection_pair.py", "prime_fibers.py", "prime_rigidity.py",
             "twin_prime_test.py", "twin_completion.py", "colour_lift.py", "moment_orbits.py")
    return dict(source_sha256={s: sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
                               for s in files},
                odd_tables=[complete_counts(n) for n in range(3, 18, 2)],
                split_example=split_example(), exhaustive=small(), positive=positive,
                p863_full=witnesses(863, False), p863_zero=witnesses(863, True))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    result = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
    print(result["exhaustive"], result["positive"])
    for group in ("p863_full", "p863_zero"):
        for row in result[group]:
            print(group, row["abs_triple"], row["trial"], row["failed_shift_pairs"])
