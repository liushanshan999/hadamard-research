"""One-sided tensor obstruction with arbitrary V-shifts of all four functions."""
from collections import Counter

import numpy as np

import direct27audit as audit
import direct27four as four
from core432 import functions


def check_block_rule():
    # All seven scalar block entries, in the order a,b,c,d,b',c',d'.
    signs = np.array([[-1, 2, 3, 4], [2, 1, 7, -6],
                      [3, -7, 1, 5], [4, 6, -5, 1]])
    bits = (np.arange(128)[:, None] >> np.arange(7)) & 1
    blocks = (1 - 2 * bits[:, abs(signs)-1]) * np.sign(signs)
    h = np.array([[(-1)**(i & j).bit_count() for j in range(4)] for i in range(4)])
    n = np.bitwise_xor.reduce(bits[:, :4], axis=1)
    r = np.bitwise_xor.reduce(bits[:, [1, 3, 4, 6]], axis=1)
    s = np.bitwise_xor.reduce(bits[:, [2, 3, 5, 6]], axis=1)
    for parity in (0, 1):
        h[0] = 1 - 2*parity
        transformed = h.T @ blocks @ h
        assert not (transformed % 4).any()
        for i in range(4):
            for j in range(4):
                expected = n ^ parity ^ ((i ^ j) % 2 * r) ^ ((i ^ j) // 2 * s)
                assert np.array_equal(transformed[:, i, j] // 4 % 2, expected)


def components():
    fs = np.asarray(functions(), dtype=np.int8).reshape(4, 27, 16)
    y = np.arange(27)[:, None]
    base = ((1 - fs[0, (y - y.T) % 27]) // 2).astype(np.uint8)
    neg = ((1 - fs[1:, (-y - y.T) % 27]) // 2).astype(np.uint8)
    pos = ((1 - fs[1:, (y + y.T) % 27]) // 2).astype(np.uint8)
    return base, neg, pos


def shifted(parts, s, t, u):
    base, neg, pos = parts
    shifts = np.array([s, t, u])
    b, c, d = [f[..., np.arange(16) ^ u] for f, u in zip(neg, shifts)]
    bp, cp, dp = [f[..., np.arange(16) ^ u] for f, u in zip(pos, shifts)]
    n = base ^ b ^ c ^ d
    r = b ^ d ^ bp ^ dp
    z = c ^ d ^ cp ^ dp
    return four.anf(np.stack([n, r, z]))


def operators(polys):
    a = four.anf(polys)[..., four.SHIFTS].transpose(0, 1, 3, 2, 4).reshape(3, 432, 432)
    return tuple([audit.pack(col) for col in mat.T] for mat in a)


def cubic(n, r, s, g):
    def residual(t):
        return audit.anf(audit.apply(n, t) ^ (audit.apply(r, t) & audit.apply(s, t)))

    base = audit.apply(audit.zero_dirs, g)
    rhs = residual(base) & audit.hmask
    pivots, relations = audit.basis([(residual(base ^ d) & audit.hmask) ^ rhs
                                     for d in audit.linear_dirs])
    selected = 0
    while rhs:
        p = rhs.bit_length() - 1
        if p not in pivots:
            return None
        rhs ^= pivots[p][0]
        selected ^= pivots[p][1]
    solution = base ^ audit.apply(audit.linear_dirs, selected)
    assert not residual(solution) & audit.hmask
    return solution, [audit.apply(audit.linear_dirs, z) for z in relations]


def quadratic(n, r, s, solutions, gs):
    def residual(t):
        return audit.anf(audit.apply(n, t) ^ (audit.apply(r, t) & audit.apply(s, t)))

    extra = [audit.anf(audit.apply(mat, audit.apply(audit.zero_dirs, g))) & audit.qmask
             for mat in (r, s) for g in gs]
    records = []
    for g in gs:
        base, free = solutions[g]
        source = residual(base)
        effects = [residual(base ^ d) ^ source for d in audit.quad_dirs]
        assert not any(v & audit.hmask for v in effects)
        vectors = [v & audit.qmask for v in effects] + extra
        vectors += [audit.anf(audit.apply(mat, base)) & audit.qmask for mat in (r, s)]
        pivots, _ = audit.basis(vectors)
        count = 0
        for index in range(1 << len(free)):
            t = base ^ audit.apply(free, index)
            value = residual(t)
            assert not value & audit.hmask
            count += audit.inside(pivots, value & audit.qmask)
        records.append((g, len(free), 162 - len(pivots), count))
    return records


def representatives():
    def step(x):
        return 2*x ^ (31 if x >= 8 else 0)
    for f in functions():
        assert all(f[j] == f[j & ~15 | step(j & 15)] for j in range(432))
    seen = set()
    for s in range(16):
        for t in range(16):
            for u in range(16):
                orbit = [(s, t, u)]
                for _ in range(4):
                    a, b, c = orbit[-1]
                    orbit.append((step(a), step(b), step(c)))
                if orbit[0] == min(orbit):
                    assert not seen.intersection(orbit)
                    seen.update(orbit)
                    yield s, t, u, len(set(orbit))
    assert len(seen) == 4096


def main():
    check_block_rule()
    parts = components()
    reference = four.kernel_polynomials()[0]
    native = shifted(parts, 0, 0, 0)
    assert np.array_equal(reference, native)
    candidates = four.search(native)
    result = Counter()
    for s, t, u, size in representatives():
        a = shifted(parts, s, t, u)
        assert np.array_equal(a[1:, :, :, four.QUADRATIC], native[1:, :, :, four.QUADRATIC])
        assert np.array_equal(a[..., 15], native[..., 15])
        assert np.array_equal(a[1:, :, :, four.HIGH], native[1:, :, :, four.HIGH])
        assert np.array_equal(a[1:], a[1:].transpose(0, 2, 1, 3))
        for side, p in zip("DE", (a, a.transpose(0, 2, 1, 3))):
            ops = operators(p)
            solutions = {g: cubic(*ops, g) for g in candidates}
            gs = [g for g in solutions if solutions[g] is not None]
            assert solutions[0] == (0, [])
            records = quadratic(*ops, solutions, gs)
            remaining = tuple(row[0] for row in records if row[-1])
            assert remaining == (0,)
            result[side, bool(s ^ t ^ u), len(gs)] += size
    for side in "DE":
        for flag in (False, True):
            counts = [result[side, flag, j] for j in (3, 4, 5)]
            assert counts == ([3375, 450, 15] if flag else [225, 30, 1])
            print(side, "nonzero sum", flag, "cubic histogram", counts, "only zero survives")


if __name__ == "__main__":
    assert __debug__
    main()
