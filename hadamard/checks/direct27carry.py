"""One-sided tensor obstruction for the 27 cyclic shifts (0,m,m,0)."""
from hashlib import sha256
import json
from pathlib import Path

import numpy as np

from core432 import functions, matrix
from direct27audit import (
    anf, apply, audit, basis, directions, hmask, inside, linear_dirs,
    onfibers, pack, qmask, quad_dirs, quartic, singles, zero_dirs,
)

Q = 432
TOP = onfibers([15])
IDENTITY = np.eye(Q, dtype=np.int16)
WALSH = np.array([[1 - 2*((i & j).bit_count() % 2) for j in range(4)]
                  for i in range(4)], dtype=np.int16)


def cols(mat):
    return [pack(col & 1) for col in mat.T]


def shifted_core(a, m):
    segment_offsets = np.repeat([0, m, m, 0], Q)
    index = np.arange(4*Q)
    perm = index // Q * Q + ((index % Q // 16 + segment_offsets) % 27)*16 + index % 16
    return a[np.ix_(perm, perm)]


def old_operators(core):
    blocks = core.reshape(4, Q, 4, Q)
    result = []
    for odd in (0, 1):
        h = WALSH.copy()
        h[0] *= 1 - 2*odd
        full = np.einsum("ia,ixjy,jb->abxy", h, blocks, h, optimize=True)
        assert not (full % 4).any()
        full //= 4
        assert (np.ptp(full.sum(axis=3), axis=2) == 0).all()
        mod2 = full & 1
        if odd:
            assert np.all(mod2 ^ first)
        else:
            first = mod2
        # G = core (H tensor I) / 2, with an integer whole-block constant removed.
        for i in range(4):
            for j in range(4):
                assert np.all(blocks[i, :, j, :] == blocks[i, :, j, :].T) or i == j
        # Recover array signs from the known sums of the original functions.
        source_sums = np.array([[-26, 6, 38, 36], [6, -26, 36, 38],
                                [38, 36, -26, 6], [36, 38, 6, -26]])
        sums = blocks[:, 0, :, :].sum(axis=2)
        array_signs = sums // source_sums
        assert np.all(np.abs(array_signs) == 1)
        assert np.array_equal(sums, array_signs*source_sums)
        assert (np.ptp(blocks.sum(axis=3), axis=1) == 0).all()
        whole = np.einsum("ij,jk->ik", array_signs, h)
        assert not (whole % 2).any()
        raw = np.einsum("ixjy,jb->ibxy", blocks, h, optimize=True)
        assert not (raw % 2).any()
        result.append((raw - whole[:, :, None, None]) // 2)
    n = first[0, 0]
    r, s = first[1, 0] ^ n, first[2, 0] ^ n
    for i in range(4):
        for j in range(4):
            assert np.array_equal(first[i, j], n ^ ((i ^ j) % 2 * r) ^ ((i ^ j) // 2 * s))
    n, r, s = map(cols, (n, r, s))
    for j in range(Q):
        for op in (n, r, s):
            output = op[j] ^ ((1 << j) if op is n else 0)
            assert not (anf(output) & hmask)
            if j % 16:
                # Check each column against the XOR translate at its fiber origin.
                shift = j % 16
                assert op[j] == swap_points(op[j - shift], shift)
    return (n, r, s), result


def swap_points(t, shift):
    for bit, mask in SWAPS:
        if shift & bit:
            t = ((t & mask) << bit) | ((t >> bit) & mask)
    return t


SWAPS = [(b, onfibers([x for x in range(16) if not x & b])) for b in (1, 2, 4, 8)]


def make_carry(g, n, r, s):
    low = [cols(mat) for mat in g[:3, 0]]
    high = [cols(mat >> 1) for mat in g[:3, 0]]
    assert low[0] == n
    for i, mat in enumerate((s, r), 1):
        assert low[i] == [a ^ b for a, b in zip(n, mat)]
        for j in range(1, 4):
            delta = g[i, j] - g[i, 0] - g[0, j] + g[0, 0]
            assert not (delta & 1).any()
            delta = delta // 2 - int(bool(i & j)) * IDENTITY
            assert not any(anf(v) & TOP for v in cols(delta))

    def carry(t):
        out = []
        for first, second in zip(low, high):
            a, b = 0, 0
            for j in singles(t):
                b ^= (a & first[j]) ^ second[j]
                a ^= first[j]
            out.append(anf(b) & TOP)
        return ((out[0] ^ out[1]) << Q) | ((out[0] ^ out[2]) << (2*Q))

    # The polar form in these directions vanishes as well, by the degree bound.
    assert not any(carry(d) for d in directions([7, 11, 13, 14, 15]))
    return carry


def prune(operators, gs):
    while True:
        rows = audit(*operators, gs)
        keep = [int(h, 16) for h, _, _, survivors in rows if survivors]
        assert keep and keep[0] == 0
        if keep == gs:
            assert rows[0][1] == 0
            return rows
        gs = keep


def check_carry(g, operators, records):
    n, r, s = operators
    carry = make_carry(g, n, r, s)

    def old(t):
        return anf(apply(n, t) ^ (apply(r, t) & apply(s, t)))

    def target(t):
        return (old(t) & qmask) | carry(t)

    extra = []
    for h, _, _, _ in records:
        u = apply(zero_dirs, int(h, 16))
        for i, op in enumerate((r, s), 1):
            extra.append((anf(apply(op, u)) & qmask) | ((anf(u) & TOP) << (Q*i)))

    survivors = []
    checked = 0
    for h, dim, _, indices in records:
        base = apply(zero_dirs, int(h, 16))
        _, ker = basis([old(base ^ d) & hmask for d in linear_dirs])
        assert len(ker) == dim
        for i in indices:
            t = base ^ apply(linear_dirs, apply(ker, i))
            assert not old(t) & hmask
            source = target(t)
            vectors = [target(t ^ d) ^ source for d in quad_dirs] + extra
            vectors += [anf(apply(op, t)) & qmask for op in (r, s)]
            vectors += [(anf(t) & TOP) << (Q*j) for j in (1, 2)]
            pivots, _ = basis(vectors)
            checked += 1
            if inside(pivots, source):
                survivors.append((h, i))
    assert survivors == [("0x0", 0)], survivors
    return checked


def main():
    rows = matrix(functions())
    raw = np.array([list(row.to_bytes(216, "little")) for row in rows], dtype=np.uint8)
    a = 1 - 2*np.unpackbits(raw, axis=1, bitorder="little").astype(np.int16)
    records = []
    for m in range(27):
        shifted = shifted_core(a, m)
        first, g_direct = old_operators(shifted.T)
        second, g_dual = old_operators(shifted)
        assert first[1:] == second[1:]
        gs = quartic(*first[1:])
        record = dict(shift=m, quartic=[hex(word) for word in gs], tested={})
        for side, operators, matrices in (("D", first, g_direct), ("E", second, g_dual)):
            candidates = prune(operators, gs)
            record["tested"][side] = [check_carry(g, operators, candidates) for g in matrices]
        records.append(record)
        print(record, flush=True)
    tested = sum(sum(pair) for row in records for pair in row["tested"].values())
    assert tested == 1516
    path = Path(__file__)
    report = dict(command="python -B -X utf8 hadamard/checks/direct27carry.py", exitCode=0,
                  sources={name: sha256(path.with_name(name).read_bytes()).hexdigest()
                           for name in ("direct27carry.py", "direct27audit.py",
                                        "core432.py", "direct27cert.txt")},
                  orientations=108, systems=tested, survivingMoments=[0, 0], shifts=records)
    path.with_suffix(".json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf8")
    print("All shifts, sides and Walsh classes: only zero moments of orders 0 and 1.")


if __name__ == "__main__":
    assert __debug__
    main()
