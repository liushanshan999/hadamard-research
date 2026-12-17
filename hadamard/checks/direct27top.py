"""Top-degree carry obstruction, invariant under the zero-sum V shifts."""
from hashlib import sha256
import json
from pathlib import Path

import numpy as np

from core432 import functions
from direct27audit import basis, inside, pack
from direct27four import anf, HIGH, QUADRATIC


Q = 27
Y = np.arange(Q)[:, None]
SHAPE = (2, Q, Q, len(QUADRATIC))
BITS = ((1 - np.array(functions(), dtype=np.int16)) // 2).reshape(4, Q, 16)


def coefficients(m, side, odd):
    e = 1 - 2*side
    h = 1 - 2*odd
    ysum = Y + Y.T
    a = BITS[0, (e*(Y - Y.T)) % Q]
    b, c = BITS[1:3, (-ysum - m) % Q]
    bp, cp = BITS[1:3, (ysum + m) % Q]
    d, dp = BITS[3, -ysum % Q], BITS[3, (ysum + 2*m) % Q]
    unshifted_g = np.stack([a*h - b - c - d,
                            -b*h - a - e*dp + e*cp,
                            -c*h + e*dp - a - e*bp])
    differences = (unshifted_g[1:] - unshifted_g[:1]).sum(axis=-1)
    assert not (differences % 2).any()

    pairs = anf(np.stack([b ^ bp, c ^ cp, d ^ dp]))
    assert not pairs[..., HIGH].any()
    n = anf(a ^ b ^ c ^ d)
    assert np.array_equal(n[..., 15], np.eye(Q))
    r, s = pairs[0] ^ pairs[2], pairs[1] ^ pairs[2]
    result = np.stack([r, s])[..., QUADRATIC]
    assert result.shape == SHAPE
    return (differences // 2) & 1, result


def cross(left, right):
    """Coefficient of x1*x2*x3*x4 in a product of quadratic forms."""
    return (left*right[..., ::-1]).sum(axis=-1) & 1


def half_weight(form):
    """Half the weight modulo two, invariant under adding an affine function."""
    return (form[..., :3]*form[..., 5:2:-1]).sum(axis=-1) & 1


def eliminate(masks, integer_sums, coefficients):
    def join(rows):
        return pack(rows.astype(np.uint8).ravel())

    data = {}
    for mask in masks:
        g = (mask >> np.arange(Q)) & 1
        qrs = np.einsum("ayzx,z->ayx", coefficients, g) & 1
        assert join(cross(*qrs)) == mask
        data[mask] = (integer_sums @ g) & 1, qrs
    kept = []
    for g in masks:
        sums, forms = data[g]
        z = forms[::-1]  # Differences of raw segments 1 and 2 from segment 0.
        rhs = join(sums ^ half_weight(z))
        columns = [g, g << Q]
        for u in masks:
            for i in (0, 1):
                columns.append((u << (Q*i)) ^ join(cross(data[u][1][i], z)))
        pivots, _ = basis(columns)
        if inside(pivots, rhs):
            kept.append(g)
    return kept


def main():
    path = Path(__file__)
    exhaustive = json.loads(path.with_name("direct27carry.json").read_text(encoding="utf8"))
    assert [r["shift"] for r in exhaustive["shifts"]] == list(range(Q))
    hashes = {name: sha256(path.with_name(name).read_bytes()).hexdigest()
              for name in ("direct27top.py", "direct27carry.json", "direct27cert.txt",
                           "direct27four.py", "direct27audit.py", "core432.py")}
    assert hashes["direct27cert.txt"] == exhaustive["sources"]["direct27cert.txt"]
    records = []
    for m, record in enumerate(exhaustive["shifts"]):
        masks = [int(g, 16) for g in record["quartic"]]
        cases = []
        for side in (0, 1):
            for odd in (0, 1):
                linear, forms = coefficients(m, side, odd)
                # The top-degree test already leaves zero on its first pass.
                kept = eliminate(masks, linear, forms)
                cases.append([hex(x) for x in kept])
                assert kept == [0], (m, side, odd, kept)
        records.append(dict(shift=m, quarticCandidates=len(masks), survivors=cases))
    report = dict(command="python -B -X utf8 hadamard/checks/direct27top.py", exitCode=0,
                  sources=hashes, cyclicShifts=Q, binaryShiftTriples=256,
                  side_and_walsh_cases=108, records=records)
    path.with_suffix(".json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf8")
    print("All 27 cyclic shifts, 256 normalized zero-sum V shifts, both sides and Walsh classes.")
    print("Only zero zeroth moments survive in all 108 reduced cases.")


if __name__ == "__main__":
    assert __debug__
    main()
