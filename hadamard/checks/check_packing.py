"""Independent fixed-order packing audit: signed slices, Hamming walks, Pascal volumes."""
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path

from check_gap_863 import retention


N, Q, SCALE = 863, 1 << 431, 10**36


def inputs():
    hashes = {}

    def read(name):
        path = Path(__file__).with_name(name+".json")
        data = path.read_bytes()
        obj = json.loads(data)
        hashes[name] = sha256(data).hexdigest()
        assert obj["source_sha256"] == sha256(path.with_suffix(".py").read_bytes()).hexdigest()
        return obj

    gap = read("check_gap_863")
    same = read("check_slice_863")
    joint = read("joint_863")
    for name, record in (("gap_863", gap), ("slice_863", same)):
        read(name)
        assert hashes[name] == record["certificate_sha256"]
    assert gap["input_sha256"]["joint_863"] == hashes["joint_863"]
    assert gap["input_sha256"]["slice_863"] == hashes["slice_863"]
    assert gap["shell"] == [57, 61] and gap["n"] == joint["n"] == N
    assert joint["Q"] == Q and F(joint["strict_scaled_errors"]["per_four_slice_max"]) < F(1, SCALE)
    return (hashes, joint, {k: F(v) for k, v in gap["bounds_dyadic"].items()},
            F(same["upper_at_60_dyadic"]["upper"]), gap["energy_maximum"])


def binomials():
    # Full row N for individual slice sizes. Fold three or four copies by
    # Vandermonde to count masks, retaining only degrees through 122.
    row = [1]
    for _ in range(N):
        row = [1]+[a+b for a, b in zip(row, row[1:])]+[1]
    assert sum(row) == 1 << N
    volumes = {}
    power = [1]+[0]*122
    for k in range(1, 5):
        power = [sum(power[j]*row[d-j] for j in range(d+1)) for d in range(123)]
        volumes[k] = sum(power[1:])
    return row, volumes, sum(power[57:62])


def signed_moments(row, retained):
    pairs = defaultdict(list)
    assert 59**2 > 4*N
    for a, b in product(range(-57, 58, 2), repeat=2):
        pairs[a*a+b*b].append((a, b))
    # Each signed ordering contributes independently, with its exact number of
    # actual words, rather than a uniform weight on its absolute-sum profile.
    orbit_mass = defaultdict(int)
    count = total = first = second = 0
    for energy, left in pairs.items():
        for front, tail in product(left, pairs.get(4*N-energy, [])):
            s = front+tail
            mass = prod(row[(N-a)//2] for a in s)
            pattern = tuple(sorted(map(abs, s)))
            t = sum(retained[pattern])
            orbit_mass[pattern] += mass
            count += 1
            total += mass
            first += mass*t
            second += mass*t*t
    assert count == 13824 and len(orbit_mass) == 42
    mean = F(first, (Q//2)*total)
    square = F(second, (Q//2)**2*total)
    assert mean**2 < square
    return dict(ordered=count, mass=total, sum_mass_T=first, sum_mass_T_squared=second,
                mean_mu=str(mean), mean_mu_squared=str(square)), dict(orbit_mass)


def probabilities(moments, b, same):
    u = F(moments["mean_mu"])
    v = F(moments["mean_mu_squared"])
    lower = F(2*SCALE-1, 2*SCALE+1)
    first = lower*u-b["e1"]-2*(b["iso"]+b["miss"])
    second = (v+u)/lower+b["bad"]+b["e2"]+b["e1"]
    assert first > F(808, 1000) and second < F(152, 100)
    success = first**2/second
    assert success > F(808, 1000)**2/F(152, 100) > F(429, 1000)
    # For an integer Z0 < 100 the deviation from rho is at least rho-99.
    rho = b["rho"]
    assert rho > 99
    few = b["mod8_absent"]/(1-F(99)/rho)**2
    close = b["integer_close"]
    assert few < F(8, 100) and close < F(2464, 10**6) and same < F(1142, 10**6)
    joint = success-few-close-same
    rounded = F(429000-80000-2464-1142, 10**6)
    assert joint > rounded > F(1, 3)
    report = dict(first_lower=first, second_upper=second, positive_lower=success, few_upper=few,
                  integer_close_upper=close, same_close_upper=same, simultaneous_lower=joint,
                  rounded_lower=rounded)
    return {key: str(value) for key, value in report.items()}


def packing(volumes, moments):
    # B includes each vertex itself. Clear all denominators before comparing
    # the lower bound on |A|/(9B) to an integer power of two.
    a_min = F((2*SCALE-1)*moments["mass"], SCALE*Q)
    assert a_min > 1 << 3012
    bottom = 1999*Q**4
    top = bottom+2001*volumes[4]*Q**3+1999*2000*volumes[3]*(Q**3+1)
    divisor = 9*top
    gap = (bottom << (3012-2683))-divisor
    assert gap > 0
    floor = (bottom << 3012)//divisor
    assert floor.bit_length() == 2684
    return dict(volume_3n=volumes[3], volume_4n=volumes[4], radius=122,
                vertex_lower=str(a_min), closed_degree_upper=str(F(top, bottom)),
                ratio_to_2pow2683=str(F(divisor+gap, divisor)),
                independent_size_floor=floor, strict_exponent=2683)


def verify():
    hashes, joint, gap, same, maximum = inputs()
    rows, volumes, shell = binomials()
    retained, top = retention()
    assert top == maximum and shell == top["masks"] and F(shell, Q) == gap["rho"]
    moments, mass = signed_moments(rows, retained)
    assert moments["mass"] == joint["row_sum_count"]
    assert mass == {tuple(r["absolute_sums"]): r["weighted_count"] for r in joint["rows"]}
    return dict(n=N, source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                input_sha256=hashes, energy_maximum=top, moments=moments,
                probabilities=probabilities(moments, gap, same), packing=packing(volumes, moments))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    data = verify()
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf8")
    for name in ("mean_mu", "mean_mu_squared"):
        print(name, float(F(data["moments"][name])))
    for name, value in data["probabilities"].items():
        print(name, float(F(value)))
    print("ratio_to_2pow2683", float(F(data["packing"]["ratio_to_2pow2683"])))
