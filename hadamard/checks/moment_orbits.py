"""Exact checks for the Galois-orbit moment criterion and bounded witnesses."""
from fractions import Fraction
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import json


P73_ROWS = (
    "1-1-111----1---11111-------11---11-1-1--1-1111-111111--1-1--11-1--1-1-11-",
    "1-----11--1-111--1-11111-1---111--11--11--111---1-11111-1--111-1--11-----",
    "1-1--11-------1-1-11111--1--1-1--11----11--1-1--1--11111-1-1-------11--1-",
    "1---11-1--11-111-1--111---1-1111111-11-1111111-1---111--1-111-11--1-11---",
)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def parse_row(word):
    if not word or any(ch not in "1-" for ch in word):
        raise ValueError("rows must contain only '1' and '-'")
    return [1 if ch == "1" else -1 for ch in word]


def direct_correlations(row):
    p = len(row)
    return [
        sum(row[x] * row[(x + t) % p] for x in range(p))
        for t in range(p)
    ]


def negative_mask(row):
    return sum((value < 0) << i for i, value in enumerate(row))


def rotate_right(bits, shift, p):
    mask = (1 << p) - 1
    shift %= p
    if shift == 0:
        return bits
    return ((bits >> shift) | (bits << (p - shift))) & mask


def packed_correlations(row):
    p = len(row)
    bits = negative_mask(row)
    return [
        p - 2 * (bits ^ rotate_right(bits, t, p)).bit_count()
        for t in range(p)
    ]


def witness_73():
    rows = [parse_row(word) for word in P73_ROWS]
    p = len(rows[0])
    assert p == 73 and prime(p)
    assert all(len(row) == p for row in rows)
    assert tuple(sum(row) for row in rows) == (1, 1, -11, 13)

    direct = [direct_correlations(row) for row in rows]
    packed = [packed_correlations(row) for row in rows]
    assert direct == packed
    total = [sum(direct[i][t] for i in range(4)) for t in range(p)]
    assert total == [4 * p] + [0] * (p - 1)
    assert all(row[0] == 1 and row[1:] == row[:0:-1] for row in rows[1:])

    canonical = ("\n".join(P73_ROWS) + "\n").encode("ascii")
    return {
        "p": p,
        "r": (p - 1) // 2,
        "r_factorization": "2^2 * 3^2",
        "row_sums": [sum(row) for row in rows],
        "aggregate_correlations": total,
        "direct_integer_matches_packed_bit_method": True,
        "canonical_rows_sha256": sha256(canonical).hexdigest(),
        "rows": list(P73_ROWS),
        "source": "https://www.cs.uleth.ca/~zaitsevv/nw/NW73.txt",
        "paper": "https://arxiv.org/html/2605.08661v2",
    }


def weight_product(k, a):
    return prod(i**i * (a + i - 1) ** (a + i - 1) for i in range(1, k + 1))


def small_orbits():
    checks = {}
    for k in range(2, 10):
        s = k + 3
        left = s ** (10 * k * s)
        right = 3 ** (k * s) * weight_product(k, 4) ** 10
        assert left > right
        checks[k] = {"positive_gap_bits": (left - right).bit_length()}
    return checks


def proper_orbit_73():
    p, r = 73, 36
    residues = {x * x % p for x in range(p)}
    row = [1 if x in residues else -1 for x in range(p)]
    # Four identical rows. Equality of spectra is equality of rotated
    # coefficients since a constant difference has zero coefficient at 0.
    corr = direct_correlations(row)
    assert corr == [p] + [2 * v - 1 for v in row[1:]]
    orbit = {tuple(corr[t * j % p] for t in range(p)) for j in range(1, r + 1)}
    assert len(orbit) == 2 and sum(corr) % p == 1
    b = 0
    divisors = [k for k in range(2, r + 1) if r % k == 0]
    for k in divisors:
        s = k + 3
        assert p ** (b * k * s) * weight_product(k, 4)**r < s ** (k * s * r)
    return {"proper_orbit_size": len(orbit), "S0_mod_p": sum(corr) % p,
            "uniform_b": b, "checked_nontrivial_divisors": divisors}


def log_atanh_bounds(x, terms=40):
    """Rational lower/upper bounds for log(x), for 1 <= x <= 2."""
    if not 1 <= x <= 2:
        raise ValueError("the range-reduced argument must lie in [1, 2]")
    z = (x - 1) / (x + 1)
    partial = 2 * sum(
        (z ** (2 * j + 1)) / (2 * j + 1) for j in range(terms)
    )
    remainder = (
        2 * z ** (2 * terms + 1)
        / ((2 * terms + 1) * (1 - z * z))
        if z
        else Fraction(0)
    )
    return partial, partial + remainder


def log_integer_bounds(n):
    exponent = n.bit_length() - 1
    mantissa = Fraction(n, 1 << exponent)
    log2_lo, log2_hi = log_atanh_bounds(Fraction(2))
    mantissa_lo, mantissa_hi = log_atanh_bounds(mantissa)
    return (
        exponent * log2_lo + mantissa_lo,
        exponent * log2_hi + mantissa_hi,
    )


def uniform_b(p, r):
    lo, hi = log_integer_bounds(p)
    b = r // (10 * hi)
    assert (10 * b) * hi <= r
    assert r < (10 * (b + 1)) * lo
    return {
        "b": b,
        "conditions": r - b,
        "log_bounds_certify_floor": True,
        "log_series_terms": 40,
    }


def bound_for_863():
    p, r, a = 863, 431, 143
    assert prime(p) and prime(r) and p == 2 * r + 1
    s = r + a - 1
    base = weight_product(r, a)
    rhs = s ** (r * s)
    step = p**s
    lhs = base
    b = 0
    while lhs * step < rhs:
        lhs *= step
        b += 1
    assert b == 34
    assert lhs < rhs < lhs * step
    uniform = uniform_b(p, r)
    assert uniform["b"] == 6
    return {
        "p": p,
        "r": r,
        "a": a,
        "s": s,
        "max_b_for_this_a": b,
        "conditions": r - b,
        "degree": 2 * (r - b - 1),
        "b34_lhs_bits": lhs.bit_length(),
        "rhs_bits": rhs.bit_length(),
        "b35_lhs_bits": (lhs * step).bit_length(),
        "b34_strict_inequality": lhs < rhs,
        "b35_strict_inequality_fails": lhs * step >= rhs,
        "uniform_a4_bound": uniform,
    }


def odd_square_partitions(target, max_sum):
    odds = range(1, max_sum + 1, 2)
    found = set()
    for x in odds:
        for y in range(x, max_sum - x + 1, 2):
            for z in range(y, max_sum - x - y + 1, 2):
                remaining = target - x * x - y * y - z * z
                if remaining < z * z:
                    continue
                w = isqrt(remaining)
                if (
                    w >= z
                    and w % 2 == 1
                    and w * w == remaining
                    and x + y + z + w <= max_sum
                ):
                    found.add((x, y, z, w))
    return sorted(found)


def flip_obstruction_863():
    p = 863
    square_sum = 4 * p
    below_78 = odd_square_partitions(square_sum, 76)
    at_78 = odd_square_partitions(square_sum, 78)
    assert not below_78
    assert at_78 == [(1, 9, 11, 57), (3, 5, 13, 57)]
    coarse = next(k for k in range(p) if k * k + k + 1 >= p)
    assert coarse == 29
    return {
        "p": p,
        "required_row_sum_square_total": square_sum,
        "coarse_flip_lower_bound": coarse,
        "minimum_sum_of_four_odd_absolute_row_sums": 78,
        "minimizing_sorted_absolute_row_sums": [list(x) for x in at_78],
        "necessary_total_flip_lower_bound": (78 - 4) // 2,
        "no_partition_with_sum_at_most_76": True,
    }


def solve():
    witness = witness_73()
    obstruction = flip_obstruction_863()
    test_orbit = proper_orbit_73()
    assert test_orbit["uniform_b"] == uniform_b(73, 36)["b"]
    return {
        "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "small_orbits": small_orbits(),
        "noncomplementary_orbit_73": test_orbit,
        "witness_73": witness,
        "order_3452_bound": bound_for_863(),
        "row_sum_flip_obstruction": obstruction,
    }


if __name__ == "__main__":
    result = solve()
    print(json.dumps(result, ensure_ascii=False, indent=2))
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(result, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )
