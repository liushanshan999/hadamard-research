"""Verify the 1728-square core directly, including both Gram matrices."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json


Q, P = 432, 431
SOURCE = Path(__file__).with_name("direct27cert.txt")


def functions():
    lines = SOURCE.read_bytes().splitlines()
    assert len(lines) == 4 and all(len(s) == Q and set(s) == {43, 45} for s in lines)
    return tuple(tuple(1 if t == 43 else -1 for t in s) for s in lines)


def point(x, y):
    return (x & 15) + 16*(y % 27)


def step(x):
    return 2*x ^ (31 if x >= 8 else 0)


def bits(labels):
    return int("".join("1" if z < 0 else "0" for z in reversed(labels)), 2)


def matrix(fs):
    a, b, c, d = fs
    mask = (1 << Q) - 1
    rows = [0]*(4*Q)
    for x in range(Q):
        def indices(s, t):
            return [point(x ^ y, s*(x//16) + t*(y//16)) for y in range(Q)]
        ta = bits([a[u] for u in indices(-1, 1)])
        u, v = indices(-1, -1), indices(1, 1)
        ub, uc, ud = (bits([f[t] for t in u]) for f in (b, c, d))
        vb, vc, vd = (bits([f[t] for t in v]) for f in (b, c, d))
        blocks = ((ta ^ mask, ub, uc, ud), (ub, ta, vd ^ mask, vc),
                  (uc, vd, ta, vb ^ mask), (ud, vc ^ mask, vb, ta))
        for i, row in enumerate(blocks):
            rows[i*Q+x] = sum(t << (j*Q) for j, t in enumerate(row))
    return rows


def gram(rows):
    assert len(rows) == 4*Q and all(0 <= r < 1 << (4*Q) for r in rows)
    counts = Counter()
    for i, x in enumerate(rows):
        for j in range(i+1):
            value = 4*Q - 2*(x ^ rows[j]).bit_count()
            assert value == 4*P*(i == j) + 4*(i//Q == j//Q)
            counts[value] += 1
    return dict(sorted(counts.items()))


def verify():
    fs = functions()
    assert all(P % i for i in range(2, 21))
    assert [sum(f) for f in fs] == [-26, 6, 38, 36]
    for f in fs:
        assert all(f[16*y+x] == f[16*y+step(x)] for y in range(27) for x in range(16))
    overlaps = []
    for v in range(Q):
        overlaps.append(sum(1 for f in fs for j in range(Q) if f[j] == -1
                            and f[point(j ^ v, j//16 + v//16)] == -1))
    r = [4*Q-4*sum(f.count(-1) for f in fs)+4*t for t in overlaps]
    assert r == [4*Q]+[4]*P
    rows = matrix(fs)
    size = 4*Q
    cols = [bits([1-2*((r >> j) & 1) for r in rows]) for j in range(size)]
    row_counts, col_counts = gram(rows), gram(cols)
    assert row_counts == col_counts
    for s in (1, 2, 4, 8, None):
        perm = [x ^ s if s is not None else (x & ~15) + step(x & 15)
                for x in range(size)]
        for i, row in enumerate(rows):
            target = rows[perm[i]]
            assert all(((row >> j) ^ (target >> k)) & 1 == 0 for j, k in enumerate(perm))
    # Nonempty closed column orbits with a specified nonzero stabilizer.
    orbits = {}
    for d in range(1, 5):
        order = 1 << d
        length = order//2
        fixed = 4
        leftover = 4*P-fixed*(order-1)
        possible = fixed % length == 0 and leftover % order == 0
        orbits[order] = dict(length=length, per_stabilizer=fixed//length if possible else None,
                             free=leftover//order if possible else None, possible_by_count=possible)
    return dict(sources={f.name: sha256(f.read_bytes()).hexdigest()
                         for f in (SOURCE, Path(__file__))},
                size=size, group_order=Q, p=P, row_sums=list(map(sum, fs)),
                negative_overlaps=dict(Counter(overlaps)), autocorrelation=dict(Counter(r)),
                gram_lower_triangle=dict(rows=row_counts, columns=col_counts),
                generators_tested=5, signed_orbit_counts=orbits)


if __name__ == "__main__":
    assert __debug__
    result = verify()
    print(result)
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(result, indent=2)+"\n", encoding="utf8")
