"""Rational certificates for disjoint neighbourhoods of four-circulant inputs."""
from fractions import Fraction as F
from hashlib import sha256
import json
from math import comb
from pathlib import Path


def positive_log(x):
    # log(x) for 1 <= x <= 2, with the positive tail bounded geometrically.
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    lo = 2*sum(z**j/j for j in range(1, 49, 2))
    return lo, lo+2*z**49/(49*(1-z*z))


LOG2 = positive_log(F(2))


def neg_log(x):
    assert 0 < x <= 1
    k = 0
    while x < 1:
        x *= 2
        k += 1
    lo, hi = positive_log(x)
    return k*LOG2[0]-hi, k*LOG2[1]-lo


def exponent(delta):
    a, b = neg_log(delta), neg_log(1-delta)
    return tuple(4*(delta*a[j]+(1-delta)*b[j])-LOG2[1-j]/2 for j in (0, 1))


def entropy():
    root = F(1712865, 10**8), F(1712866, 10**8)
    assert exponent(root[0])[1] < 0 < exponent(root[1])[0]
    radius = F(177, 10000)
    lo, hi = exponent(radius)
    assert F(92167, 10**7) < lo <= hi < F(92168, 10**7)
    decay = (F(186, 10000)-2*hi)/3
    neighbours = lo/LOG2[1]
    packing = F(7, 2)-exponent(2*radius)[1]/LOG2[0]
    assert decay > F(55, 10**6) and neighbours > F(13, 1000) and packing > F(3116, 1000)
    # Store outward rounded endpoints, all on the same decimal grid.
    scale = 10**12
    return dict(delta_star=list(map(str, root)), radius=str(radius), grid=scale,
                g=[lo*scale//1, -(-hi*scale//1)], decay_lower=decay*scale//1,
                neighbours_bits_lower=neighbours*scale//1, packing_bits_lower=packing*scale//1)


def solve():
    src = Path(__file__)
    hashes = {}

    def load(name):
        path = src.with_name(name+".json")
        raw = path.read_bytes()
        record = json.loads(raw)
        hashes[name] = sha256(raw).hexdigest()
        assert record["source_sha256"] == sha256(path.with_suffix(".py").read_bytes()).hexdigest()
        return record

    joint = load("joint_863")
    energy = load("energy_slice")
    single = load("slice_863")
    gap = load("gap_863")
    for name in ("joint_863", "energy_slice", "slice_863"):
        assert hashes[name] == gap["input_sha256"][name]
    q, eps = 1 << 431, F(1, 10**36)
    assert joint["Q"] == q and joint["strict_joint_count_bounds"][0] > 1 << 3012
    assert F(joint["strict_scaled_errors"]["per_four_slice_max"]) < eps
    assert gap["shell"] == [57, 61] and energy["radius"] == 61
    mass = {tuple(r["absolute_sums"]): r["weighted_count"] for r in joint["rows"]}
    ts = {tuple(r["absolute_sums"]): sum(r["retained_by_weight"][57:]) for r in energy["rows"]}
    assert len(mass) == len(ts) == 42 and mass.keys() == ts.keys()
    total = sum(mass.values())
    assert total == joint["row_sum_count"]
    first, second = [F(sum(mass[s]*(2*t)**k for s, t in ts.items()), total*q**k)
                     for k in (1, 2)]
    change = (2+eps)/(2-eps)
    b = {name: F(x) for name, x in gap["bounds"].items()}
    mean = first/change-2*(b["miss"]+b["iso"])-b["e1"]
    moment = (first+second)*change+b["e1"]+b["e2"]+b["bad"]
    assert mean > F(808, 1000) and 0 < moment < F(152, 100)
    positive = mean**2/moment
    assert positive > F(808, 1000)**2/F(152, 100) > F(429, 1000)
    assert b["rho"] > 99
    few = b["mod8_absent"]*(b["rho"]/(b["rho"]-99))**2
    same = F(single["upper_at_60"]["upper"])
    assert few < F(8, 100) and same < F(1142, 10**6) and b["integer_close"] < F(2464, 10**6)
    cross = positive-same-b["integer_close"]
    good = cross-few
    assert cross > F(42, 100) and good > F(1, 3)

    def volume(d):
        return sum(comb(d, j) for j in range(1, 123))

    closed = 1+F(2001*volume(3452), 1999*q)+F(2000*volume(2589)*(q**3+1), q**4)
    count = F(1 << 3012, 9)/closed
    assert count > 1 << 2683
    finite = dict(mu_average=first, mu_square_average=second, mean_lower=mean, second_upper=moment,
                  positive_lower=positive, fewer_than_100_upper=few, same_upper=same,
                  cross_no_integer_lower=cross, simultaneous_lower=good,
                  closed_degree_upper=closed, packing_lower=count)
    return dict(source_sha256=sha256(src.read_bytes()).hexdigest(), input_sha256=hashes,
                asymptotic=entropy(), n=863, finite={k: str(v) for k, v in finite.items()})


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    result = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
    print(result["asymptotic"])
    for key, value in result["finite"].items():
        print(key, float(F(value)) if key != "packing_lower" else (F(value)//1).bit_length()-1)
