"""Independent finite constants for the distance gap. All arithmetic is integral or rational."""
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import combinations_with_replacement, permutations
import json
from pathlib import Path


N, Q, LO, R = 863, 1 << 431, 57, 61
GRID, ROOT, DYADIC = 10**24, 10**30, 1 << 160


def pascal():
    rows = [[1]]
    for _ in range(4*N):
        last = rows[-1]
        rows.append(([1]+[a+b for a, b in zip(last, last[1:])]+[1])[:R+1])
    return rows


C = pascal()
SIZE = sum(C[4*N][LO:])


def convolve(a, b, start=0):
    return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(start, R+1)]


@cache
def distance(d, s, t):
    # Number of endpoints with absolute sum t at distance d from a word of
    # absolute sum s. Count a walk of length one followed by distance d-1;
    # d-step endpoints occur d times and (d-2)-step ones N-d+2 times.
    if abs(s-t) > 2*d:
        return 0
    if d == 0:
        return int(s == t)
    value = (N+s)//2*distance(d-1, abs(s-2), t)+(N-s)//2*distance(d-1, s+2, t)
    if d >= 2:
        value -= (N-d+2)*distance(d-2, s, t)
    count, residue = divmod(value, d)
    assert count >= 0 and not residue
    return count


def retention():
    # Enumerate ordered target sums, not energy buckets. Pair nonadjacent
    # coordinates and multiply ordinary coefficient lists without packing.
    shells = [s for s in combinations_with_replacement(range(1, 59, 2), 4)
              if sum(a*a for a in s) == 4*N]
    targets = sorted({v for s in shells for v in permutations(s)})
    assert len(shells) == 42 and len(targets) == 864 and 59**2 > 4*N

    @cache
    def steps(s, t):
        return [(j, c) for j in range(R+1) if (c := distance(j, s, t))]

    def two(a, b, i, j):
        row = [0]*(R+1)
        for d, x in steps(a, i):
            for e, y in steps(b, j):
                if d+e > R:
                    break
                row[d+e] += x*y
        return row

    results = {}
    for a, b, c, d in shells:
        counts = [0]*(R+1-LO)
        for i, j, k, l in targets:
            left, right = two(a, c, i, k), two(b, d, j, l)
            for r, v in enumerate(convolve(left, right, LO)):
                counts[r] += v
        assert all(0 < x <= v for x, v in zip(counts, C[4*N][LO:], strict=True))
        results[a, b, c, d] = counts
    top = max(sum(row) for row in results.values())
    maximizers = [list(s) for s, row in results.items() if sum(row) == top]
    assert F(top, SIZE) < F(4145, 10**6)
    return results, dict(masks=SIZE, retained=top, ratio=str(F(top, SIZE)), absolute_sums=maximizers)


@cache
def upper(a, b, scale):
    # Ceiling of scale*sqrt(a/b), checked by two integer comparisons.
    x, y = 0, scale
    target = a*scale**2
    while b*y*y < target:
        y *= 2
    while y-x > 1:
        t = (x+y)//2
        if b*t*t < target:
            x = t
        else:
            y = t
    assert b*(y-1)**2 < target <= b*y*y
    return y


def envelopes():
    # Each bound is multiplied by C(N,w) to keep the weighted sums integral.
    # Check the minimum orbit by trying every r, including both endpoints.
    tables = [{str(w): [] for w in (11, 15, 27)} for _ in (DYADIC, ROOT)]
    terms = 0
    for z in range(R+1):
        values = {}
        for w in range(11, R+1):
            d = max(1, w-(z+2)//5)
            assert 4*(d+1) <= N-w-z-d
            weight = C[N][w]
            sums = [0, 0]
            for j in range(d+1):
                sizes = [C[2*r][r]*C[N-w-z][j-r] for r in range(min(j, w//2)+1)]
                assert min(sizes) == sizes[-1]
                terms += 1
                count = weight if j == d else min(weight, sum(C[N-z][:j+1]) << (z+2))
                for k, scale in enumerate((DYADIC, ROOT)):
                    sums[k] += count*upper(1, min(sizes), scale)
            values[w] = [F(s, weight*t) for s, t in zip(sums, (DYADIC, ROOT), strict=True)]
        for low in (11, 15, 27):
            for k, table in enumerate(tables):
                bound = min(1, max(values[w][k] for w in range(low, R+1)))
                table[str(low)].append(-((-GRID*bound)//1))
    return tables, terms


def average(table):
    def weighted(t):
        return [c*a for c, a in zip(C[N], table[str(t)], strict=True)]

    pair = convolve(weighted(11), weighted(15))
    single = convolve(weighted(27), C[N])
    combined = [a+GRID*b for a, b in zip(pair, single, strict=True)]
    assert convolve(C[N], C[N]) == C[2*N]
    return F(combined[0], GRID**2), F(sum(convolve(combined, C[2*N], LO)), SIZE*GRID**2)


def dependent_rows():
    weights = [C[N][j]*sum(C[3*N][max(0, LO-j):R-j+1]) for j in range(R+1)]
    assert sum(weights) == SIZE
    # Sort line-density bounds; each product uses the smaller entry. All
    # pairs with a strict index inequality occur twice, ties included.
    items = sorted((F(sum(C[N][:j//2+1]), C[N][j]), weights[j]) for j in range(1, R+1))
    left = SIZE-weights[0]
    pairs = F()
    for density, count in items:
        left -= count
        pairs += density*count*(count+2*left)
    assert not left
    return weights, 4*pairs/SIZE**2


def audit(table, scale):
    def sqrt(x):
        return F(upper(x.numerator, x.denominator, scale), scale)

    g1, g2 = average(table)
    weights, dependent = dependent_rows()
    beta, inv_mass, cap = F(1, 351003), 500, F(501, 500)
    eps, eta, quartic = F(1, 10**36), F(1, 10**10), F(1, 1 << 214)
    rho = F(SIZE, Q)
    miss = F(4*weights[0], Q)
    bad = dependent*rho**2*(Q+1)*inv_mass/Q
    assert F(14098, 100) < rho < 141 and miss < F(12, 10**6) and bad < F(1, 10000)
    energy = 21*N**2+12*N+24
    free = N+1-R
    iso = F(SIZE*energy+8*weights[1]*free**3, Q*free**4)
    threshold = F(47, 100000)
    assert iso < F(54, 10000) and F(2001, 1999) < cap
    assert threshold**3/(beta*iso**2) > cap**2+inv_mass*threshold*(1+F(1, Q))
    assert eta*(2-eps) > 1920*sqrt(F(480, C[N][15]))+480**4*quartic+eps
    absent = 3*eta+(1+eta)/rho+((miss+iso)**2+bad)/rho**2
    e1 = (67200*g1+(62*480)**4*quartic+2*eps)*rho/(2-eps)
    e2 = (134400*g2+(62**2*480)**4*quartic+4*eps)*rho**2/(2-eps)
    mu = F(829, 100000)*rho
    centered = mu*(1+4*(miss+iso)+2*e1)+bad+e1+e2
    regular = sqrt(beta*centered)+beta*mu
    first, second = miss*(1+F(1, Q**3)), miss**2*(1+F(1, Q))
    missed = sqrt((first+second)*beta*inv_mass)+2*first*inv_mass/free
    short = F(1, 325479)
    integer = regular+missed+threshold+short
    exception = absent+integer
    assert integer < F(2464, 10**6) < F(26, 10000)
    assert exception < F(9557, 10**6) < F(1, 100)
    values = dict(rho=rho, miss=miss, dependent=dependent, bad=bad, iso=iso, iso_bound=threshold,
                  mod8_absent=absent, gamma_one=g1, gamma_two=g2, e1=e1, e2=e2, mu=mu,
                  centered=centered, regular=regular, missed=missed, short=short,
                  integer_close=integer, combined_exception=exception)
    return energy, {name: str(value) for name, value in values.items()}


def solve():
    retained, maximum = retention()
    (fine, coarse), terms = envelopes()
    _, rigorous = audit(fine, DYADIC)
    energy, matched = audit(coarse, ROOT)
    for key in ("gamma_one", "gamma_two", "integer_close", "combined_exception"):
        assert F(rigorous[key]) <= F(matched[key])
    # Only now read the generator's output and its inputs.
    src = Path(__file__)
    cert = src.with_name("gap_863.json")
    raw = cert.read_bytes()
    recorded = json.loads(raw)
    assert recorded["source_sha256"] == sha256(cert.with_suffix(".py").read_bytes()).hexdigest()
    assert recorded["mask_total"] == SIZE and recorded["energy_upper"] == energy
    assert recorded["gamma_by_z"] == coarse and recorded["gamma_grid"] == GRID
    for key, value in matched.items():
        assert recorded["bounds"][key] == value, key
    for name, expected in recorded["input_sha256"].items():
        path = src.with_name(name+".json")
        data = path.read_bytes()
        assert sha256(data).hexdigest() == expected
        item = json.loads(data)
        assert item["source_sha256"] == sha256(path.with_suffix(".py").read_bytes()).hexdigest()
        if name == "energy_slice":
            assert maximum == item["maxima"]["57..61"] and item["masks_by_weight"] == C[4*N]
            assert retained == {tuple(r["absolute_sums"]): r["retained_by_weight"][LO:]
                                for r in item["rows"]}
        elif name == "joint_863":
            assert item["strict_conditional_denominator"] == 351003
            assert item["joint_count_numerators_over_Q"][0]*500 > 1 << (4*N)
            assert F(item["strict_scaled_errors"]["per_four_slice_max"]) < F(1, 10**36)
        elif name == "spacing":
            assert any(row["r"] == 56 and F(row["including_exact"]) < F(1, 325479)
                       for row in item["bounds"]["short"])
    return dict(source_sha256=sha256(src.read_bytes()).hexdigest(), certificate_sha256=sha256(raw).hexdigest(),
                input_sha256=recorded["input_sha256"], n=N, shell=[LO, R], energy_maximum=maximum,
                retention_checks=len(retained)*(R+1-LO), orbit_checks=terms,
                gamma_grid=GRID, gamma_by_z_dyadic=fine, root_scale=DYADIC, matched_grid=ROOT,
                bounds_dyadic=rigorous, bounds_matched=matched,
                margin_below_one_percent=str(F(1, 100)-F(matched["combined_exception"])))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    report = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf8")
    print(report["retention_checks"], report["orbit_checks"], report["energy_maximum"]["absolute_sums"])
    for name, value in report["bounds_dyadic"].items():
        print(name, float(F(value)))
