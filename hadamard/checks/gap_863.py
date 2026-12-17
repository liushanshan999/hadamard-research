"""Rigorous bounds for a strict mod-eight / integer distance gap at n=863."""
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
import json
from math import comb
from pathlib import Path

from slice_863 import N, Q, EPS, QUARTIC, ball, linear, root_up


R, LO = 61, 57
BETA = F(1, 351003)
MASS = F(2, 1000)
ETA = F(1, 10**10)


def inputs():
    hashes = {}
    for name in ("joint_863", "spacing", "slice_863", "energy_slice"):
        path = Path(__file__).with_name(name+".json")
        raw = path.read_bytes()
        data = json.loads(raw)
        assert data["source_sha256"] == sha256(path.with_suffix(".py").read_bytes()).hexdigest()
        hashes[name] = sha256(raw).hexdigest()
        if name == "energy_slice":
            table = data["maxima"]["57..61"]
            assert table["masks"] == volume(4*N)
            assert table["retained"] == max(sum(row["retained_by_weight"][LO:])
                                            for row in data["rows"])
            assert F(table["retained"], volume(4*N)) < F(4145, 10**6)
    return hashes


@cache
def volume(n, taken=0):
    return sum(comb(n, r) for r in range(max(0, LO-taken), R+1-taken))


def envelope():
    # For a given t != 0,U take the two largest weights in its mask.
    # If the largest exceeds 26, it suffices to use just that row.
    grid = 10**24
    bounds = {}
    for z in range(R+1):
        worst = 0
        for w in range(R, 10, -1):
            cutoff = max(1, w-(z+2)//5)
            bound = linear(w, z, cutoff, 1)
            worst = max(worst, -(-bound.numerator*grid//bound.denominator))
            if w in (11, 15, 27):
                bounds[w, z] = min(worst, grid)
    total = volume(4*N)
    one = F(bounds[15, 0]*bounds[11, 0], grid**2)+F(bounds[27, 0], grid)
    big = sum(comb(N, z)*volume(3*N, z)*bounds[27, z] for z in range(R+1))
    pair = sum(comb(N, z)*comb(N, v)*volume(2*N, z+v)*bounds[15, z]*bounds[11, v]
               for z in range(R+1) for v in range(R+1-z))
    two = F(big*grid+pair, total*grid**2)
    return one, two, {str(w): [bounds[w, z] for z in range(R+1)] for w in (11, 15, 27)}


def solve():
    hashes = inputs()
    size = volume(4*N)
    rho = F(size, Q)
    miss = F(4*volume(3*N), Q)
    # Four choices of the dependent row. Condition on the more restrictive
    # of the two field-line events at fixed weights w and z.
    marginal = [F(comb(N, w)*volume(3*N, w), size) for w in range(R+1)]
    assert sum(marginal) == 1
    line = [F(ball(N, w//2), comb(N, w)) for w in range(R+1)]
    dependent = 4*sum(marginal[w]*marginal[z]*min(line[w], line[z])
                      for w in range(1, R+1) for z in range(1, R+1))
    bad = dependent*rho**2*(1+F(1, Q))/MASS
    assert bad < F(1, 10000)

    # Delete a last position in each of four rows; additive energy of each
    # remaining last-position map is bounded by counting odd multiplicities.
    energy = 3*N*N+6*N*N+24*ball(N, 2)
    iso = rho*(F(energy, (N+1-R)**4)+4*marginal[1]*F(2, N+1-R))
    assert iso < F(54, 10000)
    assert F(14098, 100) < rho < 141
    assert miss < F(12, 10**6)
    iso_bound = F(47, 100000)
    cap = F(1002, 1000)
    assert F(2001, 1999) < cap
    assert BETA*iso**2*(cap**2+(1+F(1, Q))*iso_bound/MASS) < iso_bound**3

    # Unrestricted targets: only b is special, so the mask label itself
    # may be U. The frequency map is injective even in that case.
    assert (4*480*root_up(F(480, comb(N, 15)))+480**4*QUARTIC+EPS)/(2-EPS) < ETA
    loss = miss+iso
    absent = (loss**2+rho*(1+ETA)+3*ETA*rho**2+bad)/rho**2

    # S targets: the row-energy projection is a unit phase on the start slice.
    g1, g2, table = envelope()
    deviations = []
    for k, gamma in enumerate((g1, g2), 1):
        linear_error = 2*k*480*70*gamma
        quadratic_error = 62**(4*k)*480**4*QUARTIC
        deviations.append(rho**k*(linear_error+quadratic_error+2**k*EPS)/(2-EPS))
    e1, e2 = deviations
    mu = 2*rho*F(4145, 10**6)
    centered = mu+e1+e2+bad+2*mu*(2*loss+e1)
    regular = BETA*mu+root_up(BETA*centered)
    # Missing rows: for f != 0 use an unconditional second moment. For
    # f = 0 delete one last bit in a row of weight at least two.
    missed = root_up(BETA*(miss*(1+F(1, Q**3))+miss**2*(1+F(1, Q)))/MASS)
    missed += miss*F(2, N+1-R)*(1+F(1, Q**3))/MASS
    short = F(1, 325479)
    integer = short+missed+regular+iso_bound
    exception = absent+integer
    record = dict(n=N, shell=[LO, R], source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                  input_sha256=hashes, mask_total=size, energy_upper=energy,
                  gamma_grid=10**24, gamma_by_z=table)
    results = dict(rho=rho, miss=miss, dependent=dependent, bad=bad, iso=iso, iso_bound=iso_bound,
                   mod8_absent=absent, gamma_one=g1, gamma_two=g2, e1=e1, e2=e2, mu=mu,
                   centered=centered, regular=regular, missed=missed, short=short,
                   integer_close=integer, combined_exception=exception)
    for key, value in results.items():
        print(key, float(value))
    assert integer < F(26, 10000) and exception < F(1, 100)
    record["bounds"] = {k: str(v) for k, v in results.items()}
    return record


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    result = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
