"""Exact bounds for nearest mod-eight neighbours with all four row sums fixed."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
import json
from math import comb, factorial, isqrt, prod
from pathlib import Path


N = 863
Q = 1 << 431
EPS = F(1, 10**36)
QUARTIC = F(1, 2**214)
SCALE = 10**30
MIN_MASS = F(736, 10**10)
PREFIX = 172316166


def root_up(x):
    a = x.numerator * SCALE**2
    b = x.denominator
    k = isqrt((a-1)//b)+1 if a else 0
    assert k*k*b >= a and (not k or (k-1)**2*b < a)
    return F(k, SCALE)


def validate_inputs():
    hashes = {}
    for name in ("joint_863", "slice_spacing"):
        src = Path(__file__).with_name(name+".py")
        raw = src.with_suffix(".json").read_bytes()
        data = json.loads(raw)
        assert data["source_sha256"] == sha256(src.read_bytes()).hexdigest()
        hashes[name] = sha256(raw).hexdigest()
        if name == "joint_863":
            assert data["Q"] == Q and data["signed_ordered_classes"] == 13824
            assert data["prefix_denominator"] == PREFIX
            assert F(data["strict_scaled_errors"]["per_four_slice_max"]) < EPS
            assert len(data["rows"]) == 42
            for row in data["rows"]:
                a = sorted(row["absolute_sums"])
                assert a[1] <= 33 and a[-1] <= 57
                assert row["signed_orderings"] >= 192
                assert row["per_ordering"] > MIN_MASS*2**(4*N)
        else:
            assert sum(t["phase_tests"] for t in data["phases"]) == 248
    assert 70*comb(N, 415) > 2**N and 480*comb(N, 403) > 2**N
    assert F(1, 2**216)+F(1, 2**216)+F(2*Q, 2**N) < QUARTIC
    return hashes


def choices(a, w):
    return comb(a, w//2)*comb(N-a, w//2)


@cache
def ball(n, d):
    return sum(comb(n, j) for j in range(d+1))


@cache
def linear(w, z, cutoff, loss):
    # Match a constant separately on each of the two cells outside the other mask.
    assert 4*(cutoff+1) <= N-w-z-cutoff

    def orbit(d):
        r = min(d, w//2)
        return comb(2*r, r)*comb(N-w-z, d-r)

    result = root_up(F(1, orbit(cutoff)))
    for d in range(cutoff):
        chance = min(1, F(4*2**z*ball(N-z, d), comb(N, w)))
        result += chance*root_up(F(loss, orbit(d)))
    return result


def short():
    # For two or more active rows keep both weight constraints. The two
    # smallest positive masks are used in Cauchy, the rest pointwise.
    gamma = {w: linear(w, 0, w, 1) for w in range(2, 61, 2)}
    inv_u = (480*70)**2
    main = error = quad = single = F()
    count = 0
    for ws in combinations_with_replacement(range(0, 61, 2), 4):
        if not 0 < sum(ws) <= 60:
            continue
        mult = 24//prod(factorial(v) for v in Counter(ws).values())
        masks = mult*prod(comb(N, w) for w in ws)
        count += masks
        active = [w for w in ws if w]
        unit = F(masks, Q)/(2-EPS)
        if len(active) == 1:
            single += unit*2*inv_u
            continue
        main += unit*4*prod(F(choices(431, w), comb(N, w)) for w in active)
        mass = prod([480, 480, 70, 70][:len(active)])
        error += unit*2*root_up(F(mass))*prod(gamma[w] for w in active[2:])
        quad += unit*F(2*inv_u, 2**144)
    # Independently expand ((1+x)^N + (1-x)^N)^4 / 16 at even degrees.
    assert 8*count == sum(comb(4*N, d)+3*(-1)**(d//2)*comb(2*N, d//2)
                          +4*sum((-1)**i*comb(N, i)*comb(3*N, d-i) for i in range(d+1))
                          for d in range(2, 61, 2))
    total = main+error+quad+single
    assert total < F(115, 100000)
    return dict(nonzero_masks=count, gamma={w: str(t) for w, t in gamma.items()},
                special=str(main), other_linear=str(error), quadratic=str(quad),
                one_active=str(single), upper=str(total))


def long(radius, widths, loss, gamma, eta, mu_floor):
    patterns = [ws for ws in product(widths, repeat=4) if sum(ws) == radius]
    assert min(sum(w >= 14 for w in ws) for ws in patterns) >= 2
    assert all(loss*choices(403, w) > comb(N, w) for w in widths)
    assert N//2-28-max(widths)//2+1 >= 380
    amin = sum(prod(choices(a, w) for a, w in zip((415, 415, 403, 403), ws, strict=True))
               for ws in patterns)
    mu = F(2*amin, Q)
    assert mu > mu_floor
    # Self-orthogonality gives at most sum_{j <= w/2} C(n,j)
    # words of weight w on any one field line, by polynomial interpolation.
    bad = {w: F(ball(N, w//2), comb(N, w)) for w in widths}
    assert max(bad.values()) < eta
    gammas = {}
    for w in widths:
        if w < 14:
            continue
        for z in [0, *widths]:
            g, d = min((linear(w, z, t, loss), t) for t in range(9, 23))
            assert g < gamma, (w, z, g)
            gammas[f"{w},{z}"] = [d, str(g)]
    relative = []
    for k in (1, 2):
        # Partition the linear errors by the first nonspecial mask label.
        inv_sqrt = 70*480*loss**(2*k)
        linear_error = F(2*k, 2**(k+1))*gamma**2*inv_sqrt
        quadratic_error = QUARTIC*inv_sqrt**2/F(2**(k+1))
        relative.append(linear_error+quadratic_error)
    first, second = relative
    inv_p = 480*loss**2
    one_bad = eta*inv_p**2
    two_bad = F(3, 2)*eta**2*inv_p**4
    off = second+one_bad+two_bad
    lost = F(1, 190)
    # Unconditional centre mass divided by its main term is in 1 +/- EPS.
    diagonal = (1+first)/mu
    absent = (lost**2+2*first+off+diagonal+EPS)/(1-EPS)
    present = (1-lost-first)**2/((1+EPS)*(1+off+diagonal))
    return dict(radius=radius, widths=widths, patterns=len(patterns),
                minimum_balanced_masks=amin, mu_lower=str(mu),
                proportional={w: str(v) for w, v in bad.items()},
                gamma_threshold=str(gamma), gamma_by_width=gammas, loss=loss,
                eta=str(eta), first=str(first), second=str(second),
                one_bad=str(one_bad), two_or_more_bad=str(two_bad),
                diagonal=str(diagonal), absent=str(absent), present=str(present))


def solve():
    hashes = validate_inputs()
    low = short()
    at64 = long(64, [14, 16, 18], 6, F(6, 10**7), F(54, 10**15), 1715)
    at62 = long(62, list(range(10, 23, 2)), 7, F(4, 10**6), F(67, 10**12), F(256, 100))
    except_62_64 = F(low["upper"])+F(at64["absent"])
    exact_62 = F(at62["present"])-F(low["upper"])
    original_exact = 1/(192*MIN_MASS*PREFIX*F(1999, 1000))
    assert F(low["upper"]) < F(1142, 10**6) and F(at64["absent"]) < F(636, 10**6)
    assert original_exact < F(206, 10**6) and except_62_64+original_exact < F(1, 500)
    assert exact_62-original_exact > F(2, 3)
    return dict(n=N, source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                input_sha256=hashes, upper_at_60=low, masks_62=at62, masks_64=at64,
                exception_outside_62_64=str(except_62_64), mass_at_62_lower=str(exact_62),
                exact_centre_upper=str(original_exact),
                combined_exception=str(except_62_64+original_exact),
                nonexact_at_62_lower=str(exact_62-original_exact))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    record = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(record, indent=2)+"\n", encoding="utf8")
    for name in ("combined_exception", "nonexact_at_62_lower"):
        print(name, float(F(record[name])))
