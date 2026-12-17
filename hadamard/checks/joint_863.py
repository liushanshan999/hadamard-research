"""Integer certificates for simultaneous row-sum and mod-eight filtering at n=863."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement, permutations, product
import json
from math import comb, factorial, isqrt, prod
from pathlib import Path


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def even_weight(n, a):
    w = (n-a)//2
    return w if w % 2 == 0 else n-w


def representatives(n):
    values = range(1, isqrt(4*n-3)+1, 2)
    for row in combinations_with_replacement(values, 4):
        if sum(a*a for a in row) != 4*n:
            continue
        w = [even_weight(n, a) for a in row]
        assert all(even_weight(n, -a) == b for a, b in zip(row, w, strict=True))
        assert sum(b//2 for b in w) % 2 == (n-1)//2 % 2
        count = 16*factorial(4)//prod(factorial(v) for v in Counter(row).values())
        size = prod(comb(n, b) for b in w)
        yield dict(absolute_sums=row, even_weights=w, signed_orderings=count,
                   per_ordering=size, weighted_count=count*size)


def two_squares(n):
    # Count signed ordered pairs by their energy. Binomials use Pascal's rule.
    line = [1]
    for _ in range(n):
        line = [1]+[a+b for a, b in zip(line, line[1:])]+[1]
    entries = [(a*a, line[j]) for j, a in enumerate(range(-n, n+1, 2)) if a*a <= 4*n]
    sizes, counts = Counter(), Counter()
    for (u, x), (v, y) in product(entries, repeat=2):
        sizes[u+v] += x*y
        counts[u+v] += 1
    return [sum(d[s]*d[4*n-s] for s in d) for d in (sizes, counts)]


def walsh(values):
    out = values.copy()
    stride = 1
    while stride < len(out):
        for i in range(0, len(out), 2*stride):
            for j in range(i, i+stride):
                x, y = out[j], out[j+stride]
                out[j], out[j+stride] = x+y, x-y
        stride *= 2
    return out


def small(n):
    # One method uses mismatch counts. The other uses binary overlaps on even sets.
    h = n//2
    q = 1 << h
    limit = (1 << n)-1
    by_sum = {a: [0]*q for a in range(-n, n+1, 2)}
    for a in range(1 << n):
        s = n-2*a.bit_count()
        mask = a if a.bit_count() % 2 == 0 else limit ^ a
        raw = overlap = 0
        for t in range(1, h+1):
            rot = ((a << t) | (a >> (n-t))) & limit
            raw |= (((rot ^ a).bit_count()//2) & 1) << (t-1)
            shifted = ((mask >> t) | (mask << (n-t))) & limit
            overlap |= ((mask & shifted).bit_count() & 1) << (t-1)
        assert raw == overlap and raw.bit_count() % 2 == (mask.bit_count()//2) % 2
        by_sum[s][raw] += 1
    transforms = {a: walsh(row) for a, row in by_sum.items()}
    for a, row in by_sum.items():
        assert row == by_sum[-a] and sum(row) == comb(n, (n-a)//2)
        assert abs(transforms[a][-1]) == sum(row)
    pairs = Counter()
    for a, b in product(by_sum, repeat=2):
        if a*a+b*b > 4*n:
            continue
        for i, x in enumerate(by_sum[a]):
            if x:
                for j, y in enumerate(by_sum[b]):
                    if y:
                        pairs[a*a+b*b, i ^ j] += x*y
    direct = sum(v*pairs[4*n-e, i ^ (q-1)] for (e, i), v in pairs.items())
    terms = []
    moments = []
    for r in representatives(n):
        a = r["absolute_sums"]
        nums = [(-1)**j.bit_count()*prod(transforms[t][j] for t in a) for j in range(q)]
        assert nums[0] == nums[-1] == r["per_ordering"]
        assert sum(nums) % q == 0
        terms.append(r["signed_orderings"]*sum(nums)//q)
        # Fix one possible first output. Compare the conditional error on
        # every second output with the pair histogram, including zeros.
        b, c, d, e = a
        first = next(i for i, w in enumerate(by_sum[b]) if w)
        cd = Counter()
        for i, u in enumerate(by_sum[d]):
            if u:
                for j, v in enumerate(by_sum[e]):
                    if v:
                        cd[i ^ j] += u*v
        size = sum(by_sum[d])*sum(by_sum[e])
        coeff = [(-1)**((i & (first ^ (q-1))).bit_count())*x*y for i, (x, y)
                 in enumerate(zip(transforms[d], transforms[e], strict=True))]
        coeff[0] = coeff[-1] = 0
        error = walsh(coeff)
        for i, w in enumerate(by_sum[c]):
            if w:
                assert error[i] == q*cd[i ^ first ^ (q-1)]-2*size
        moment = sum(w*t*t for w, t in zip(by_sum[c], error, strict=True))
        assert sum(t*t for t in error) == q*sum(t*t for t in coeff)
        assert moment <= max(by_sum[c])*q*sum(t*t for t in coeff)
        moments.append(str(Fraction(moment, sum(by_sum[c])*size**2)))
    assert direct == sum(terms)
    return dict(n=n, sign_rows=1 << n, joint_count=direct, representative_count=len(terms),
                conditional_second_moments=moments)


def prefix_data():
    source = Path(__file__).with_name("prefix_bound.json")
    check = source.with_name("check_prefix_bound.json")
    record = json.loads(source.read_bytes())
    audit = json.loads(check.read_bytes())
    assert record["source_sha256"] == digest(source.with_suffix(".py"))
    assert audit["certificate_sha256"] == digest(source)
    for name, value in audit["source_sha256"].items():
        assert digest(source.with_name(name)) == value
    den = {}
    for r, expected in ((1, 12862), (3, 172316166)):
        item = next(c for c in record["certificates"] if c["r"] == r)
        den[r] = item["prefix_denominator"]
        assert den[r] == expected and item["full_denominator"] == (1 << 431)*den[r]
        assert any(c["r"] == r and c["denominator"] == den[r] for c in audit["inequalities"])
    return den, {s.name: digest(s) for s in (source, check)}


def slice_bounds(rows, n, k, den):
    # The smallest two layers supply the L2 estimates. Round the square
    # root up before summing, so the joint count bounds stay integral.
    error = 0
    for row in rows:
        x, y, _, _ = sorted(comb(n, w) for w in row["even_weights"])
        ceiling = isqrt(x*y-1)+1
        assert (ceiling-1)**2 < x*y <= ceiling**2
        bound = (1 << (3*n-k))*ceiling
        row["scaled_error_per_ordering"] = bound
        error += row["signed_orderings"]*bound
    ordered = sorted({t for row in rows for t in permutations(row["absolute_sums"])})
    assert len(ordered) == 864
    mass = {s: Fraction(comb(n, (n-s)//2), 1 << n) for t in ordered for s in t}
    worst3sq = worst2 = exact2 = Fraction()
    for a, b, c, d in ordered:
        i, j, l = sorted((mass[b], mass[c], mass[d]))
        worst3sq = max(worst3sq, Fraction(1, (1 << k)*i*j*l*l))
        mean_square = Fraction(1, (1 << k)*mass[b]*mass[c]*mass[d]*max(mass[c], mass[d]))
        if mean_square > worst2:
            worst2, hardest = mean_square, (a, b, c, d)
        exact2 = max(exact2, Fraction(100, 199*4*den*mass[c]*mass[d]))
    assert worst3sq < Fraction(106, 10**20)**2
    assert worst2 < Fraction(1603, 10**39)
    assert worst2/4 < Fraction(4006, 10**40)
    assert exact2 < Fraction(1, 10)
    return error, dict(ordered_absolute_classes=len(ordered),
                       per_three_slice_squared=str(worst3sq),
                       second_row_mean_square=str(worst2), worst_absolute_sums=hardest,
                       no_mod8_completion=str(worst2/4), absolute_error_at_least_0_01=str(10000*worst2),
                       conditional_exact_on_good_pairs=str(exact2), prefix_one_denominator=den)


def solve():
    n, h = 863, 431
    q = 1 << h
    assert all(n % p for p in range(2, isqrt(n)+1))
    assert pow(2, h, n) == 1 and len({s*pow(2, i, n) % n for s in (-1, 1)
                                     for i in range(h)}) == n-1
    diagonal = min(max(n-1-t, t) for t in range(n+1))
    k = (diagonal+2)//3
    assert diagonal == 431 and k == 144
    rows = list(representatives(n))
    weight = sum(r["weighted_count"] for r in rows)
    cases = sum(r["signed_orderings"] for r in rows)
    assert len(rows) == 42 and cases == 13824
    assert two_squares(n) == [weight, cases]
    assert 2*q-1 < 2*q
    denominators, hashes = prefix_data()
    error, pair = slice_bounds(rows, n, k, denominators[1])
    worst4 = max(Fraction(r["scaled_error_per_ordering"], r["per_ordering"]) for r in rows)
    weighted = Fraction(error, weight)
    assert worst4 < Fraction(913, 10**41) and weighted < Fraction(696, 10**41)
    bounds = [2*weight-error, 2*weight+error]
    outward = [bounds[0]//q, -(-bounds[1]//q)]
    assert (1 << 3012) < outward[0] < outward[1] < (1 << 3013)
    total = 1 << (4*n)
    decimal_s = weight*10**25//total
    decimal_joint = [b*10**25//total for b in bounds]
    assert decimal_s == 10184882333370936011472
    assert decimal_joint == [20369764666741872022945]*2
    den = denominators[3]
    conditional = den*bounds[0]//total
    assert conditional == 351003 and den*bounds[0] > total*conditional
    return dict(source_sha256=digest(Path(__file__)), prefix_sha256=hashes,
                n=n, Q=q, rank_after_diagonal_min=diagonal, disjoint_rank_lower=k,
                absolute_classes=len(rows), signed_ordered_classes=cases,
                sign_quadruples=total, row_sum_count=weight,
                strict_scaled_errors=dict(per_four_slice_max=str(worst4),
                                          on_row_sums=str(weighted), **pair),
                joint_numerator_error=error, joint_count_numerators_over_Q=bounds,
                strict_joint_count_bounds=outward,
                floor_at_25_places=dict(row_sums=decimal_s, Q_times_joint=decimal_joint),
                prefix_denominator=den, strict_conditional_denominator=conditional,
                small_checks=[small(m) for m in (3, 5, 7, 11, 13, 19)], rows=rows)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    result = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n",
                                                 encoding="utf-8")
    print(result["absolute_classes"], result["signed_ordered_classes"],
          result["strict_conditional_denominator"], result["floor_at_25_places"])
    print(result["small_checks"])
