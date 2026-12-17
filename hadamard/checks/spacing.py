"""Translation counts on the mod-eight locus, and exact distance bounds at 863."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from math import comb, prod
from pathlib import Path


def checked(name):
    path = Path(__file__).with_name(name + ".json")
    raw = path.read_bytes()
    data = json.loads(raw)
    assert data["source_sha256"] == sha256(path.with_suffix(".py").read_bytes()).hexdigest()
    return data, sha256(raw).hexdigest()


def small_field(n, modulus, root):
    """Compute the sign of each local intersection by the absolute trace."""
    size = 1 << (modulus.bit_length()-1)

    def mul(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            a <<= 1
            if a & size:
                a ^= modulus
            b >>= 1
        return c

    def power(x, k):
        y = 1
        for _ in range(k):
            y = mul(x, y)
        return y

    assert all(power(a, size-1) == 1 for a in range(1, size))
    roots = [power(root, k) for k in range(n)]
    assert len(set(roots)) == n and power(root, n) == 1
    todo = set(range(1, n))
    orbits = []
    while todo:
        start = min(todo)
        i, h = start, 0
        while i in todo:
            todo.remove(i)
            todo.remove(n-i)
            i, h = 2*i % n, h+1
        assert i in (start, n-start)
        orbits.append((start, h))

    def local_count(active, a, h):
        q = 1 << h
        if not active:
            assert a == 0
            return q**7-q**3
        if not a:
            return q**6-q**3
        assert power(a, q) == a
        x = power(a, q-2)
        trace = 0
        for _ in range(h):
            trace ^= x
            x = mul(x, x)
        assert trace in (0, 1)
        return q**6 + (1-2*trace)*q**3

    def value(e, i):
        t = 0
        for j in range(n):
            if (e >> j) & 1:
                t ^= roots[(i*j) % n]
        return t

    def profile(e):
        pairs = [(value(e, i), value(e, -i)) for i, _ in orbits]
        return tuple((bool(a or b), mul(a, b)) for a, b in pairs)

    def combine(u, v):
        return tuple((p or q, a ^ b) for (p, a), (q, b) in zip(u, v, strict=True))

    def total(u):
        # The four DC bits are free.
        return 16*prod(local_count(p, a, h)
                       for (p, a), (_, h) in zip(u, orbits, strict=True))

    return orbits, profile, combine, total


def compare(record):
    # The other method uses the full integral correlation histograms, not field traces.
    n = record["n"]
    modulus, root = {3: (7, 2), 5: (19, 8), 7: (11, 2), 9: (67, 6), 15: (19, 2)}[n]
    orbits, profile, combine, total = small_field(n, modulus, root)
    hist = Counter()
    if record["exhaustive"]:
        single = Counter(profile(e) for e in range(1 << n))
        pairs = Counter()
        for a, x in single.items():
            for b, y in single.items():
                pairs[combine(a, b)] += x*y
        for a, x in pairs.items():
            for b, y in pairs.items():
                hist[total(combine(a, b))] += x*y
        assert sum(hist.values()) == 1 << (4*n)
    else:
        for rows, _, hits, count in record["samples"]:
            a, b, c, d = map(profile, rows)
            assert hits == total(combine(combine(a, b), combine(c, d)))
            hist[hits] += count
    direct = Counter()
    for row in record["counts"]:
        direct[row["hits"]] += row["masks"]
    assert hist == direct
    return dict(n=n, modulus=modulus, root=root, orbits=orbits, exhaustive=record["exhaustive"],
                masks=sum(hist.values()), distribution=sorted(hist.items()))


def distance_bounds(shell, audit):
    n = 863
    q = 2**431
    assert q == shell["Q"] and shell["disjoint_rank_lower"] == 144
    assert shell["strict_conditional_denominator"] == 351003
    joint = F(20369764666741872022945, 10**25)
    assert joint * 2**(4*n) < shell["joint_count_numerators_over_Q"][0]
    assert F(shell["strict_scaled_errors"]["per_four_slice_max"]) < F(1, 1000)
    for row in shell["rows"]:
        a = row["absolute_sums"]
        assert max(a) <= 57 and sorted(a)[1] <= 33
    assert 480*comb(n, (n-57)//2) > 2**n and 70*comb(n, (n-33)//2) > 2**n
    assert 14*57 < n and 14**2*480 < comb(n, 2) and n**2*480 < comb(n, 4)
    bias = F(70, n*14**2)
    phase_error = F(2*480**4, 2**144)
    assert 2*(1+bias)+phase_error < F(2001, 1000)

    def ball(length, r):
        return sum(comb(length, k) for k in range(1, r+1))

    for item in audit["bounds"]:
        assert item["nonzero_masks"] == ball(4*n, item["radius"])
    lower, upper = [], []
    for r, expected in [(55, 350549), (56, 325479), (57, 61870), (58, 1278), (59, 22)]:
        a, b = ball(4*n, r), 4*ball(3*n, r)
        nearby = F(2001*a, 1999*q) + F(b*(q**3+1), q**4)/joint
        exception = nearby + F(1, 351003)
        assert expected == 1//exception and expected*exception < 1
        lower.append(dict(r=r, volume=a, missed_row_bound=b, other_mod8=str(nearby),
                          including_exact=str(exception), denominator=expected))
    for r, expected in [(62, 15), (63, 827), (64, 43841), (65, 2285131)]:
        good = (n-1-r)*comb(4*n, r)//(n+1-r)
        no_hit = (F(q**3+1, q**2*good) + F(1, q) + F(2, q**3))/joint
        assert expected == 1//no_hit and expected*no_hit < 1
        upper.append(dict(r=r, nonisotropic_lower=good, no_other_mod8=str(no_hit),
                          denominator=expected))
    assert F(1, 1278)+F(1, 827) < F(1, 500)
    return dict(n=n, Q=q, scaled_joint_lower=str(joint), bias_bound=str(bias),
                phase_error=str(phase_error), short=lower, long=upper,
                simultaneous=dict(nearest_other_mod8=[59, 63], nearest_exact_at_least=59,
                                  exception_strictly_below="1/500"))


def solve():
    shell, h1 = checked("joint_863")
    direct, h2 = checked("check_spacing")
    assert h1 == direct["n863"]["joint_863_sha256"]
    # H_2(a/b) < 1/8 iff b^(8b) < 2^b (a^a (b-a)^(b-a))^8.
    def below(a, b):
        return b**(8*b) < (1 << b)*(a**a*(b-a)**(b-a))**8

    assert below(17, 1000) and below(107, 6250) and not below(1713, 100000)
    return dict(source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                joint_863_sha256=h1, check_spacing_sha256=h2,
                entropy_root_bracket=["0.01712", "0.01713"],
                comparisons=[compare(row) for row in direct["lengths"]],
                bounds=distance_bounds(shell, direct["n863"]))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    data = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf8")
    print([(row["n"], row["masks"]) for row in data["comparisons"]])
    for side in ("short", "long"):
        print([(row["r"], row["denominator"]) for row in data["bounds"][side]])
