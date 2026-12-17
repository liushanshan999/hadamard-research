"""Universal component bound at p^2 q^2. All polynomial tests are integral."""
from hashlib import sha256
from math import comb
from pathlib import Path
import json


ORDERS = ((1, 0), (2, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2))
DEGREES = [(i, j) for i in range(5) for j in range(5-i)]


def partitions(s=(0,)):
    if len(s) == len(ORDERS):
        yield s
        return
    for color in range(max(s)+2):
        yield from partitions((*s, color))


def physical(s):
    out = list(s[:4])
    for k, (i, j) in enumerate(ORDERS[4:], 4):
        colors = {s[i-1]} ^ {s[1+j]} ^ {s[k]}
        if len(colors) != 1:
            return None
        out.append(colors.pop())
    return tuple(out)


def connected(s, color, dc):
    points = {pair for pair, c in zip(ORDERS, s) if c == color}
    if dc == color:
        points.add((0, 0))
    seen = {points.pop()}
    while points:
        more = {(i, j) for i, j in points if any(i == x or j == y for x, y in seen)}
        if not more:
            return False
        seen.update(more)
        points -= more
    return True


def weights(p, q, spatial):
    def factor(r, i):
        if not i:
            return 1
        return (r-1)*r**(2-i if spatial else i-1)
    return [factor(p, i)*factor(q, j) for i, j in ORDERS]


def deficit(s, t, dc, color, u, v):
    p, q = 3+u, 5+u+v
    size = sum(w for w, c in zip(weights(p, q, True), t) if c == color)
    rank = sum(w for w, c in zip(weights(p, q, False), s) if c == color) + (dc == color)
    return size-2*rank


def certificate(s, t, dc, color):
    values = {(u, v): deficit(s, t, dc, color, u, v) for u, v in DEGREES}
    diffs = [sum((-1)**(i+j-r-h)*comb(i, r)*comb(j, h)*values[r, h]
                 for r in range(i+1) for h in range(j+1)) for i, j in DEGREES]
    if min(diffs) < 0:
        return None
    # Independent evaluation outside the interpolation triangle.
    for u, v in ((0, 0), (3, 6), (12, 7)):
        assert deficit(s, t, dc, color, u, v) == sum(
            w*comb(u, i)*comb(v, j) for (i, j), w in zip(DEGREES, diffs))
    return diffs


def solve():
    counts = {}
    checked, certs, last = 0, [], []
    for s in partitions():
        checked += 1
        c = max(s)+1
        t = physical(s)
        if t is None:
            continue
        assert c <= 5
        group = counts.setdefault(c, dict(parity=0, connected=0, with_dc_options=0, excluded=0))
        group["parity"] += 1
        if c < 4:
            continue
        dc_options = [dc for dc in range(-1, c) if all(connected(s, j, dc) for j in range(c))]
        group["connected"] += bool(dc_options)
        group["with_dc_options"] += len(dc_options)
        for dc in dc_options:
            row = dict(spectral="".join(map(str, s)), physical="".join(map(str, t)), dc=dc)
            for color in range(c):
                coeff = certificate(s, t, dc, color)
                if coeff is not None:
                    certs.append(dict(**row, color=color, differences=coeff))
                    group["excluded"] += 1
                    break
            else:
                last.append(row)
    assert checked == 4140 and sum(s["parity"] for s in counts.values()) == 484
    assert last == [dict(spectral="01120031", physical="01121232", dc=1)]
    # Colors 2 and 3 require p^2 < 2q and q < 2p. Thus p < 4.
    possible = [(p, q) for p in range(3, 4, 2) for q in range(p+2, 2*p, 2) if p*p < 2*q]
    assert possible == [(3, 5)]
    s, t = [tuple(map(int, last[0][key])) for key in ("spectral", "physical")]
    size_zero = sum(w for w, c in zip(weights(3, 5, True), t) if not c)
    assert last[0]["dc"] != 0 and size_zero == 6 and size_zero % 4 != 0
    assert all(deficit(s, t, 1, j, 0, 0) < 0 for j in range(4))
    return dict(source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                orders=ORDERS, degrees=DEGREES, partitions=checked,
                parity_by_components={k: v["parity"] for k, v in counts.items()},
                screening={k: v for k, v in counts.items() if k >= 4},
                final_case=last[0], final_primes=possible, zero_sum_support=size_zero,
                certificates=certs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    result = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
    print(result["screening"], result["final_case"])
