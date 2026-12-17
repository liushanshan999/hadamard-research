"""Second calculation of fixed-sum distance bounds, with Pascal rows and dyadic roots."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path


N, Q = 863, 1 << 431
EPS = F(1, 10**36)
DYADIC, DECIMAL = 1 << 160, 10**30


def triangle():
    rows = [[1]]
    row = [1]
    for n in range(1, N+1):
        row = [1]+[a+b for a, b in zip(row, row[1:])]+[1]
        rows.append(row if n == N else row[:61])
    return rows


C = triangle()


def shells():
    pairs = defaultdict(list)
    for a, b in product(range(-57, 58, 2), repeat=2):
        pairs[a*a+b*b].append((a, b))
    sizes = Counter()
    for e, group in pairs.items():
        for left, right in product(group, pairs.get(4*N-e, [])):
            sizes[tuple(sorted(map(abs, left+right)))] += 1
    assert 59**2 > 4*N and len(sizes) == 42 and sum(sizes.values()) == 13824
    assert min(sizes.values()) == 192 and all(v[1] <= 33 and v[-1] <= 57 for v in sizes)
    mass = min(prod(C[N][(N-a)//2] for a in v) for v in sizes)
    assert F(mass, 1 << (4*N)) > F(736, 10**10)
    assert 70*C[N][415] > 1 << N and 480*C[N][403] > 1 << N
    assert F(480**2*70, 1 << 144) < EPS
    exact = 1/(192*F(736, 10**10)*172316166*F(1999, 1000))
    return dict(classes=len(sizes), ordered=sum(sizes.values()), smallest_orbit=min(sizes.values()),
                minimum_slice_size=mass, exact_upper=str(exact))


@cache
def roots(a, b):
    """Upper endpoints for sqrt(a/b). Search by integer bisection, with no float."""
    lo, hi = 0, (a+1)*DYADIC
    while hi-lo > 1:
        k = (hi+lo)//2
        if b*k*k <= a*DYADIC**2:
            lo = k
        else:
            hi = k
    if b*lo**2 == a*DYADIC**2:
        hi = lo
    # Also reconstruct the generator's coarser grid to check its exact outputs.
    t = lo*DECIMAL//DYADIC
    t += b*t*t < a*DECIMAL**2
    assert b*(t-1)**2 < a*DECIMAL**2 <= b*t**2
    assert hi*DECIMAL <= t*DYADIC
    return hi, t


def coefficients(w, z, loss, stops):
    """Compute C(N,w) times the linear bounds on two integer scales at once."""
    masks, volume = C[N][w], 0
    weighted = [0, 0]
    for d in range(max(stops)+1):
        values = [C[2*r][r]*C[N-w-z][d-r] for r in range(min(d, w//2)+1)]
        assert min(values) == values[-1]
        size = min(values)
        if d in stops:
            assert 4*(d+1) <= N-w-z-d
            yield d, [v+masks*t for v, t in zip(weighted, roots(1, size), strict=True)]
        volume += C[N-z][d]
        weight = min(masks, volume << (z+2))
        for i, t in enumerate(roots(loss, size)):
            weighted[i] += weight*t


def balanced(a, k):
    return C[a][k]*C[N-a][k]


def square(poly, degree):
    return [sum(poly[j]*poly[d-j] for j in range(d+1)) for d in range(degree+1)]


def many_masks(poly):
    fourth = square(square(poly, 30), 30)
    return sum(fourth[1:])-4*sum(poly[1:])


def compositions(total, k):
    if k == 1:
        yield (total,)
        return
    for j in range(1, total-k+2):
        for tail in compositions(total-j, k-1):
            yield (j, *tail)


def at_most_sixty():
    # Count labelled rows by coefficient convolution. A half-weight k means
    # exactly k positive entries and k negative entries change signs.
    all_even = [C[N][2*k] for k in range(31)]
    equal = [balanced(431, k) for k in range(31)]
    assert all(max(balanced(a, k) for a in range(403, 461)) == equal[k] for k in range(31))
    many, one = many_masks(all_even), 4*sum(all_even[1:])
    gamma = {w: next(coefficients(w, 0, 1, [w]))[1] for w in range(2, 61, 2)}
    weights, errors = 0, [F(), F()]
    scales = (DYADIC, DECIMAL)
    for k in (2, 3, 4):
        terms = [0, 0]
        positions = C[4][k]
        for total in range(k, 31):
            for pattern in compositions(total, k):
                weights += positions*prod(all_even[j] for j in pattern)
                u, v, *rest = sorted(pattern)
                factor = all_even[u]*all_even[v]
                for i in (0, 1):
                    terms[i] += factor*prod(gamma[2*j][i] for j in rest)
        for i, t in enumerate(roots(480**2*70**(k-2), 1)):
            errors[i] += F(2*positions*t*terms[i], scales[i]**(k-1))
    assert weights == many
    mass = Q*(2-EPS)
    main = 4*many_masks(equal)/mass
    leftover = 2*(480*70)**2/mass
    quad, single = many*leftover/(1 << 144), one*leftover
    total = [main+v/mass+quad+single for v in errors]
    assert total[0] <= total[1] < F(115, 100000)
    return dict(nonzero_masks=many+one, special=str(main), quadratic=str(quad),
                one_active=str(single), other_linear=str(errors[1]/mass), upper=str(total[1]),
                gamma={str(w): str(F(g[1], DECIMAL*C[N][w])) for w, g in gamma.items()}), {
                    "other_linear": str(errors[0]/mass), "upper": str(total[0])}


def large(radius, widths, loss, gamma, eta):
    # Two rows have absolute sums <= 33, the other two <= 57. The lowest
    # balanced-mask counts are attained at the ends of these intervals.
    degree = radius//2
    def pair(a, weighted):
        p = [0]*(degree+1)
        for w in widths:
            k = w//2
            low = min(balanced(x, k) for x in range(a, N-a+1))
            assert low == balanced(a, k) and loss*low > C[N][w]
            p[k] = low if weighted else 1
        return square(p, degree)

    def coefficient(weighted):
        left, right = pair(415, weighted), pair(403, weighted)
        return sum(a*b for a, b in zip(left, reversed(right), strict=True))

    assert 3*12+max(widths) < radius and 403-max(widths)//2+1 >= 380
    count = coefficient(True)
    mu = F(count, Q//2)
    proportional = {str(w): str(F(sum(C[N][:w//2+1]), C[N][w])) for w in widths}
    assert max(map(F, proportional.values())) < eta
    table, maximum = {}, F()
    for w in widths:
        if w < 14:
            continue
        for z in [0, *widths]:
            samples = list(coefficients(w, z, loss, range(9, 23)))
            d, (fine, coarse) = min(samples, key=lambda p: p[1][1])
            dyadic = F(fine, DYADIC*C[N][w])
            decimal = F(coarse, DECIMAL*C[N][w])
            assert dyadic <= decimal < gamma
            table[f"{w},{z}"] = [d, str(decimal)]
            maximum = max(maximum, dyadic)
    assert F(2, 1 << 216)+F(Q, 1 << (N-1)) < F(1, 1 << 214)
    x = 480*70*loss**2
    y = x*loss**2
    first = gamma**2*x/2+F(x*x, 1 << 216)
    second = gamma**2*y/2+F(y*y, 1 << 217)
    bad = eta*(480*loss**2)**2
    multiple = 3*bad**2/2
    diag = (1+first)/mu
    second_total = 1+second+bad+multiple+diag
    drop = F(1, 190)
    missing = (second_total-1+drop**2+2*first+EPS)/(1-EPS)
    present = (1-drop-first)**2/(second_total*(1+EPS))
    return dict(radius=radius, widths=widths, patterns=coefficient(False),
                minimum_balanced_masks=count, mu_lower=str(mu), proportional=proportional,
                gamma_by_width=table, gamma_threshold=str(gamma), eta=str(eta), loss=loss,
                first=str(first), second=str(second), one_bad=str(bad),
                two_or_more_bad=str(multiple), diagonal=str(diag),
                absent=str(missing), present=str(present)), str(maximum)


def conclusions(short, missing, present, exact):
    outside, inside = short+missing, present-short
    exception, lower = outside+exact, inside-exact
    assert short < F(1142, 10**6) and missing < F(636, 10**6)
    assert exact < F(206, 10**6)
    assert exception < F(1982, 10**6) < F(1, 500)
    assert lower > F(691105, 10**6) > F(2, 3)
    return dict(exception_outside_62_64=str(outside), mass_at_62_lower=str(inside),
                exact_centre_upper=str(exact), combined_exception=str(exception),
                nonexact_at_62_lower=str(lower))


def verify():
    shell = shells()
    short, fine = at_most_sixty()
    m62, max62 = large(62, list(range(10, 23, 2)), 7, F(1, 250000), F(67, 10**12))
    m64, max64 = large(64, [14, 16, 18], 6, F(3, 5000000), F(54, 10**15))
    assert F(m62["mu_lower"]) > F(64, 25) and F(m64["mu_lower"]) > 1715
    terms = F(m64["absent"]), F(m62["present"]), F(shell["exact_upper"])
    results = conclusions(F(fine["upper"]), *terms)
    coarse = conclusions(F(short["upper"]), *terms)
    # Do not read the generator's record until both calculations have finished.
    src = Path(__file__)
    certificate = src.with_name("slice_863.json")
    raw = certificate.read_bytes()
    recorded = json.loads(raw)
    assert recorded["source_sha256"] == sha256(certificate.with_suffix(".py").read_bytes()).hexdigest()
    for name, expected in recorded["input_sha256"].items():
        assert expected == sha256(src.with_name(name+".json").read_bytes()).hexdigest()
    for key, estimate in dict(n=N, upper_at_60=short, masks_62=m62, masks_64=m64, **coarse).items():
        assert estimate == recorded[key], key
    return dict(source_sha256=sha256(src.read_bytes()).hexdigest(),
                certificate_sha256=sha256(raw).hexdigest(), n=N, shells=shell,
                root_scale=DYADIC, matched_grid=DECIMAL, upper_at_60_dyadic=fine,
                special=short["special"], masks_62=m62, masks_64=m64,
                max_gamma_dyadic_at_selected_cutoffs={"62": max62, "64": max64},
                conclusions_dyadic=results, conclusions_matched=coarse,
                margin_below_one_over_500=str(F(1, 500)-F(coarse["combined_exception"])),
                margin_above_two_over_three=str(F(coarse["nonexact_at_62_lower"])-F(2, 3)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    data = verify()
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf8")
    print("60", float(F(data["special"])), float(F(data["upper_at_60_dyadic"]["other_linear"])))
    for radius in (62, 64):
        row = data[f"masks_{radius}"]
        print(radius, row["patterns"], float(F(row["mu_lower"])),
              float(F(data["max_gamma_dyadic_at_selected_cutoffs"][str(radius)])),
              float(max(map(F, row["proportional"].values()))))
    for name, value in data["conclusions_dyadic"].items():
        print(name, float(F(value)))
