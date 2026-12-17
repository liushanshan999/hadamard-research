"""Exact inversion of a two-row correlation target modulo 16, for odd lengths."""
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
import json
from pathlib import Path

from colour_lift import linear
from moment_orbits import (P73_ROWS, direct_correlations, negative_mask,
                           packed_correlations, parse_row, prime)


P59_ROWS = (
    "11----1111---11--1---1-11-111--111-11-1---1--11---1111-----",
    "1----11-1111-1-111-1-11-111-1--1-111-11-1-111-1-1111-11----",
    "1--1----1111-1-1-1--1--1---11--11---1--1--1-1-1-1111----1--",
    "1-----1---1-1--111111--1---111111---1--111111--1-1---1-----",
)


def representative(t, n):
    return min(t % n, -t % n)


def row(code, n):
    half = [1 - 2 * ((code >> i) & 1) for i in range(n // 2)]
    return [1] + half + half[::-1]


def encode(values):
    n = len(values)
    assert values[0] == 1 and values[1:] == values[:0:-1]
    return negative_mask(values[1:n // 2 + 1])


@lru_cache(None)
def doubling(n):
    """Orbits of multiplication by 2 on the inversion pairs, excluding 0."""
    left = set(range(1, n // 2 + 1))
    out = []
    while left:
        orbit = []
        v = min(left)
        while v in left:
            left.remove(v)
            orbit.append(v)
            v = representative(2 * v, n)
        assert v == orbit[0]
        out.append(tuple(orbit))
    return tuple(out)


@lru_cache(None)
def system(n, m):
    """Build h^2 + m*h, and independently count the nonzero field components."""
    r = n // 2
    signs = row(m, n)
    mask = negative_mask(signs)
    bits = [int(x < 0) for x in signs]
    base = tuple((v - n) // 4 for v in packed_correlations(signs)[1:r + 1])
    mat = []
    for t in range(1, r + 1):
        half = representative(t * ((n + 1) // 2), n)
        coeff = 1 << (half - 1)
        for j in range(1, r + 1):
            coeff ^= (bits[t-j] ^ bits[t+j]) << (j - 1)
        mat.append(coeff)

    # m times the Frobenius-fixed subspace has dimension w. Its basis images
    # are products by orbit sums, computed by rotating the *full* n-bit word.
    pivots = {}
    for orbit in doubling(n):
        vec = 0
        for i in orbit:
            for j in (i, n-i):
                vec ^= ((mask << j) & ((1 << n)-1)) | (mask >> (n-j))
        while vec:
            pivot = vec.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = vec
                break
            vec ^= pivots[pivot]
    w = len(pivots)
    assert len(linear(mat)[1]) == w
    return base, mat, w


def invert(target):
    """Input Q(1)..Q(r). Return all unordered modulo-16 candidates, not exact solutions."""
    r = len(target)
    n = 2 * r + 1
    assert all((v - 2*n) % 4 == 0 for v in target)
    e = [0] + [(v - 2*n) // 4 for v in target]
    m = sum((e[representative(2*j, n)] % 2) << (j-1) for j in range(1, r+1))
    base, mat, w = system(n, m)
    delta = [x-y for x, y in zip(e[1:], base)]
    assert all(z % 2 == 0 for z in delta)
    part, basis = linear([a | ((z // 2 % 2) << r) for a, z in zip(mat, delta)])
    pairs = set()
    if part is not None:
        solutions = [part]
        for vector in basis:
            solutions += [v ^ vector for v in solutions]
        pairs = {tuple(sorted((h, h ^ m))) for h in solutions}
        assert len(pairs) == 1 << max(0, w-1)
    return pairs, w


def recover(a, b):
    n = len(a)
    assert n == len(b) and n > 1 and n % 2 == 1
    target = [-x-y for x, y in zip(packed_correlations(a), packed_correlations(b))]
    pairs, w = invert(target[1:n//2+1])
    exact = set()
    for i, j in pairs:
        c, d = (packed_correlations(row(code, n)) for code in (i, j))
        diff = [x+y-z for x, y, z in zip(c, d, target)]
        assert diff[0] == 4*n and all(v % 16 == 0 for v in diff[1:])
        if not any(diff[1:]):
            exact.add((i, j))
    return pairs, w, exact


def exhaustive(n):
    r = n // 2
    table = defaultdict(set)
    rows = [row(i, n) for i in range(1 << r)]
    corr = [direct_correlations(f)[1:r+1] for f in rows]
    for i, j in combinations_with_replacement(range(1 << r), 2):
        sig = tuple((x+y) % 16 for x, y in zip(corr[i], corr[j]))
        table[sig].add((i, j))
        u = 1
        for _ in range(1, n):
            u = (2*u) % n
            if all(sig[t-1] == sig[representative(u*t, n)-1] for t in range(1, r+1)):
                assert all(f[t] == f[(u*u*t) % n] for f in (rows[i], rows[j])
                           for t in range(n))
            if u in (1, n-1):
                break
    sizes = Counter()
    for target in product(range(2, 16, 4), repeat=r):
        pairs, _ = invert(target)
        assert pairs == table.get(target, set())
        sizes[len(pairs)] += 1
    # Independent prediction from the product of the per-field enumerators.
    coeff = [1]
    for orbit in doubling(n):
        q = 1 << len(orbit)
        coeff = [q*x + (q-1)*(q//2)*y for x, y in zip(coeff+[0], [0]+coeff)]
    formula = Counter({0: 4**r - sum(coeff)})
    for w, count in enumerate(coeff):
        formula[1 << max(w-1, 0)] += count
    assert sizes == formula
    assert max(sizes) == 1 << (len(doubling(n))-1)
    return {"n": n, "target_count": 4**r, "unordered_pair_count": sum(map(len, table.values())),
            "factor_degrees": list(map(len, doubling(n))), "fiber_sizes": sorted(sizes.items()),
            "solvable_targets_by_active_components": coeff}


def gram_check(rows):
    """Expand all rows of the signed Goethals-Seidel array; no correlation code."""
    n = len(rows[0])
    blocks = (
        ((0, -1, 0), (1, 1, -1), (2, 1, -1), (3, 1, -1)),
        ((1, 1, -1), (0, 1, 0), (3, -1, 1), (2, 1, 1)),
        ((2, 1, -1), (3, 1, 1), (0, 1, 0), (1, -1, 1)),
        ((3, 1, -1), (2, -1, 1), (1, 1, 1), (0, 1, 0)),
    )
    words = []
    for block_row in blocks:
        for x in range(n):
            values = [s * rows[i][(d*(x+y) if d else y-x) % n]
                      for i, s, d in block_row for y in range(n)]
            assert len(values) == 4*n and set(values) <= {-1, 1}
            bits = sum((v == 1) << k for k, v in enumerate(values))
            assert all((bits ^ old).bit_count() == 2*n for old in words)
            words.append(bits)
    assert len(words) == 4*n
    return len(words) * (len(words)-1) // 2


def witness(words):
    a, b = map(parse_row, words[:2])
    n = len(a)
    possible, w, exact = recover(a, b)
    # The reference completion is not passed to the solver.
    c, d = map(parse_row, words[2:])
    reference = tuple(sorted((encode(c), encode(d))))
    assert reference in exact
    for i, j in exact:
        corr = [direct_correlations(v) for v in (a, b, row(i, n), row(j, n))]
        assert list(map(sum, zip(*corr))) == [4*n] + [0]*(n-1)
    return {"n": n, "source": f"https://www.cs.uleth.ca/~zaitsevv/nw/NW{n}.txt",
            "canonical_rows_sha256": sha256(("\n".join(words)+"\n").encode("ascii")).hexdigest(),
            "factor_degrees": list(map(len, doubling(n))), "active_components": w,
            "mod16_unordered": len(possible), "exact_unordered": len(exact),
            "recovered_reference": True, "reference_half_codes": reference,
            "order": 4*n, "gram_off_diagonal_pairs": gram_check([a, b, c, d])}


def nine_boundary():
    n = 9
    arows = [[1] + list(tail) for tail in product((-1, 1), repeat=8)]
    corr = [direct_correlations(f)[1:5] for f in arows]
    targets = {}
    for i, j in combinations_with_replacement(range(len(arows)), 2):
        targets[tuple(-x-y for x, y in zip(corr[i], corr[j]))] = (i, j)
    sc = [direct_correlations(row(i, n))[1:5] for i in range(16)]
    counts = Counter()
    example = None
    for i, j in combinations_with_replacement(range(16), 2):
        q = tuple(x+y for x, y in zip(sc[i], sc[j]))
        if q not in targets:
            continue
        counts["exact_symmetric_tails"] += 1
        for modulus in (8, 16):
            if all((q[t-1] - q[representative(2*t, n)-1]) % modulus == 0 for t in range(1, 5)):
                counts[f"invariant_mod{modulus}"] += 1
                x, y = targets[q]
                example = [arows[x], arows[y], row(i, n), row(j, n)]
    assert (counts["exact_symmetric_tails"], counts["invariant_mod8"],
            counts["invariant_mod16"]) == (45, 12, 0)
    assert gram_check(example) == 630
    return {**counts, "invariant_mod16": 0,
            "example": ["".join("1" if v > 0 else "-" for v in f) for f in example]}


def sharpness(n):
    first = [1] * n
    if n % 4 == 3:
        first[0] = -1
    pairs, w, exact = recover(first, first)
    assert w == len(doubling(n)) and len(pairs) == 1 << (w-1)
    return {"n": n, "components": w, "mod16_unordered": len(pairs),
            "exact_unordered": len(exact)}


def order_3452():
    n = 863
    assert prime(n) and prime(431) and pow(2, 431, n) == 1
    assert pow(2, 862, n*n) == 176053 and len(doubling(n)) == 1
    qr = {x*x % n for x in range(n)}
    legendre = [1 if x in qr else -1 for x in range(n)]
    assert direct_correlations(legendre) == [n]+[-1]*(n-1)
    cand, w, exact = recover(legendre, legendre)
    assert w == 1 and not cand and not exact
    assert 1725 % 9 not in {(x*x+y*y) % 9 for x in range(9) for y in range(9)}
    # The full set of constant residue targets, independent of A and B.
    counts = {}
    for v in (2, 6, 10, 14):
        pairs, _ = invert([v]*431)
        counts[v] = len(pairs)
        for i, j in pairs:
            sums = [sum(row(h, n)) for h in (i, j)]
            assert sum(z*z for z in sums) > 4*n
    return {"length": n, "order_of_2": 431, "two_pow_862_mod_863_squared": 176053,
            "constant_Q_residue_to_mod16_count": counts,
            "constant_Q_residue_exact_count": 0, "legendre_mod16_count": len(cand),
            "two_squares_1725_excluded_mod9": True}


def solve():
    swapped = ["11--1", "1-11-"]
    f, g = map(parse_row, swapped)
    assert all(f[2*t % 5] == g[t] and g[2*t % 5] == f[t] for t in range(5))
    assert f != g
    return {
        "source_sha256": {s: sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
                          for s in ("reflection_pair.py", "colour_lift.py", "moment_orbits.py")},
        "known_witnesses": [witness(words) for words in (P59_ROWS, P73_ROWS)],
        "all_mod16_targets": [exhaustive(n) for n in range(3, 16, 2)],
        "square_needed_n5": swapped,
        "mod8_boundary_n9": nine_boundary(),
        "sharp_bounds": [sharpness(n) for n in (9, 27, 81, 243, 729, 863)],
        "order_3452": order_3452(),
    }


if __name__ == "__main__":
    data = json.dumps(solve(), ensure_ascii=False, indent=2) + "\n"
    Path(__file__).with_suffix(".json").write_text(data, encoding="utf-8")
    print(data, end="")
