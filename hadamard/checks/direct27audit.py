"""Independent bit-sliced check of the one-sided tensor obstruction."""
from pathlib import Path
import random
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "hadamard" / "checks"))
from core432 import functions, matrix


def pack(bits):
    return int.from_bytes(np.packbits(bits, bitorder="little").tobytes(), "little")


def singles(n):
    while n:
        b = n & -n
        yield b.bit_length() - 1
        n ^= b


def apply(columns, t):
    v = 0
    for i in singles(t):
        v ^= columns[i]
    return v


def basis(columns):
    pivots = {}
    relations = []
    for j, value in enumerate(columns):
        selector = 1 << j
        while value:
            p = value.bit_length() - 1
            if p not in pivots:
                pivots[p] = (value, selector)
                break
            value ^= pivots[p][0]
            selector ^= pivots[p][1]
        if not value:
            relations.append(selector)
    return pivots, relations


def inside(pivots, t):
    while t:
        p = t.bit_length() - 1
        if p not in pivots:
            return False
        t ^= pivots[p][0]
    return True


def onfibers(indices):
    return sum(1 << (16*y+x) for y in range(27) for x in indices)


linear = [x for x in range(16) if x.bit_count() == 1]
quadratic = [x for x in range(16) if x.bit_count() == 2]
high = [x for x in range(16) if x.bit_count() > 2]
hmask = onfibers(high)
qmask = onfibers(quadratic)
zeta_masks = [(i, onfibers([x for x in range(16) if not x & i])) for i in linear]


def anf(t):
    for i, m in zeta_masks:
        t ^= (t & m) << i
    return t


def moments(t):
    for i, m in zeta_masks:
        t ^= (t >> i) & m
    return t


def directions(indices):
    return [moments(1 << (y*16+i)) for y in range(27) for i in indices]


zero_dirs = directions([0])
linear_dirs = directions(linear)
quad_dirs = directions(quadratic)


def operators():
    src = matrix(functions())
    raw = np.array([list(row.to_bytes(216, "little")) for row in src], dtype=np.uint8)
    a = 1 - 2*np.unpackbits(raw, axis=1, bitorder="little").astype(np.int16)
    h = np.array([[1, 1, 1, 1], [1, -1, 1, -1],
                  [1, 1, -1, -1], [1, -1, -1, 1]], dtype=np.int16)
    for side in (a.T, a):
        blocks = side.reshape(4, 432, 4, 432)
        first = None
        for sign in (1, -1):
            h[0] = sign
            f = np.zeros((4, 4, 432, 432), dtype=np.int16)
            for i in range(4):
                for j in range(4):
                    f += (h[i, :, None] * h[j, None, :])[:, :, None, None] * blocks[i, :, j, :]
            assert (f % 4 == 0).all()
            f //= 4
            assert (np.ptp(f.sum(axis=3), axis=2) == 0).all()
            m = f & 1
            if first is None:
                first = m
            else:
                assert np.all(first ^ m)
        n = first[0, 0]
        r, s = first[0, 1] ^ n, first[0, 2] ^ n
        for i in range(4):
            for j in range(4):
                assert np.array_equal(first[i, j], n ^ ((i ^ j) % 2 * r) ^ ((i ^ j) // 2 * s))
        nsr = tuple([pack(col) for col in mat.T] for mat in (n, r, s))
        for j in range(432):
            d = moments(1 << j)
            degree = 2 - (j % 16).bit_count()
            allowed = onfibers([x for x in range(16) if x.bit_count() <= degree])
            for k, mat in enumerate(nsr):
                value = apply(mat, d) ^ (d if k == 0 else 0)
                assert not anf(value) & ~allowed
        # Compare the full transformed matrix and the compressed responses.
        rng = random.Random(1728)
        for _ in range(20):
            v = [rng.getrandbits(432) for _ in range(4)]
            t, u, w = v[0]^v[1]^v[2]^v[3], v[1]^v[3], v[2]^v[3]
            assert t == moments(moments(t)) == anf(anf(t))
            vector = np.array([[x >> j & 1 for j in range(432)] for x in v])
            for i in range(4):
                expected = pack((first[i].transpose(1, 0, 2).reshape(432, -1) @ vector.ravel()) & 1)
                got = (apply(nsr[0], t) ^ apply(nsr[1], u ^ (i % 2 * t))
                       ^ apply(nsr[2], w ^ (i // 2 * t)))
                assert expected == got
        yield nsr


def quartic(r, s):
    # One bit per g in each low-19-bit slab. Use all six complementary products.
    low = 19
    width = 1 << low
    ones = (1 << width) - 1
    masks = [ones // ((1 << (1 << i)) + 1) << (1 << i) for i in range(low)]
    terms = []
    for y in range(27):
        row = []
        for mat in (r, s):
            coeff = [anf(apply(mat, d)) >> (16*y) for d in zero_dirs]
            row.append([])
            for x in quadratic:
                word = sum(((c >> x) & 1) << j for j, c in enumerate(coeff))
                row[-1].append((apply(masks, word & ((1 << low)-1)), word >> low))
        terms.append(list(zip(row[0], reversed(row[1]))))
    answers = []
    for hi in range(1 << (27-low)):
        valid = ones
        for y, pairs in enumerate(terms):
            out = masks[y] if y < low else ones * ((hi >> (y-low)) & 1)
            for (a, x), (b, z) in pairs:
                if (hi & x).bit_count() & 1:
                    a = ~a
                if (hi & z).bit_count() & 1:
                    b = ~b
                out ^= a & b
            valid &= ~out
            if not valid:
                break
        answers.extend((hi << low) + lo for lo in singles(valid))
    return answers


def audit(n, r, s, gs):
    def residual(t):
        return anf(apply(n, t) ^ (apply(r, t) & apply(s, t)))

    extra = [anf(apply(mat, apply(zero_dirs, g))) & qmask for mat in (r, s) for g in gs]
    records = []
    for g in gs:
        base = apply(zero_dirs, g)
        assert residual(base) & hmask == 0
        _, kernel = basis([residual(base ^ d) & hmask for d in linear_dirs])
        free = [apply(linear_dirs, selector) for selector in kernel]
        source = residual(base)
        effects = [residual(base ^ d) ^ source for d in quad_dirs]
        assert not any(v & hmask for v in effects)
        vectors = [v & qmask for v in effects] + extra
        vectors += [anf(apply(mat, base)) & qmask for mat in (r, s)]
        pivots, _ = basis(vectors)
        survivors = []
        for index in range(1 << len(free)):
            t = base ^ apply(free, index)
            value = residual(t)
            assert not value & hmask
            if inside(pivots, value & qmask):
                survivors.append(index)
        records.append((hex(g), len(free), 162 - len(pivots), survivors))
    return records


if __name__ == "__main__":
    assert __debug__
    direct, dual = operators()
    assert direct[1:] == dual[1:]
    gs = quartic(*direct[1:])
    assert len(basis(gs)[0]) == 4
    print("quartic", [hex(x) for x in gs])
    for side, matrices in zip("DE", (direct, dual)):
        records = audit(*matrices, gs)
        print(side, records)
        assert [row for row in records if row[-1]] == [("0x0", 0, 0, [0])]
