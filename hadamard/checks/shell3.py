"""Cubic interpolation on the norm-three orbits of simply laced root systems."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import json
import numpy as np


def types():
    # name, minimum squared length, negation internal, spectrum with parity.
    # The rank cutoff is for eigenvalue bounds, not a dimension cutoff.
    for v in range(2, 25):
        for j in range(1, v//2+1):
            w = F(j*(v-j), v)
            if w > 3:
                continue
            yield (f'A{v-1}.{j}', w, v == 2*j,
                   [((j-i)*(v-j-i)-i, i % 2, F(comb(v, i)-comb(v, i-1) if i else 1, comb(v, j)))
                    for i in range(j+1)])
    for j in range(1, 4):
        yield (f'A+.{j}', F(j*(25-j), 25), False, [(-j, j % 2, F(1))])
    for v in range(4, 13):
        yield (f'S{v}', F(v, 4), v % 2 == 0,
               [(((v-2*i)**2-v)//2, i % 2, F(comb(v, i), 2**(v-1+(2*i == v))))
                for i in range(v//2+1)])
    # The positive eigenvalue of D_v in its vector orbit cannot contribute.
    yield ('V', F(1), True, [(-2, 0, F(1, 2)), (0, 1, F(1, 2))])
    yield ('E6', F(4, 3), False, [(16, 0, F(1, 27)), (4, 1, F(6, 27)), (-2, 0, F(20, 27))])
    yield ('E7', F(3, 2), True, [(27, 0, F(1, 56)), (9, 1, F(7, 56)),
                                  (-1, 0, F(27, 56)), (-3, 1, F(21, 56))])


def table():
    families = sorted(types(), key=lambda row: row[1])
    for _, w, _, spec in families:
        assert sum(p for _, _, p in spec) == 1
        assert min(e for e, _, _ in spec) >= -2*w

    def visit(i, budget, internal, dist, names):
        # If -x belongs to the same orbit, only its odd eigenspace is used.
        bad = dist[-4, 0]+dist[-4, 1]
        if not budget and internal:
            bad = 2*dist[-4, 1]
        yield names, bad
        for j in range(i, len(families)):
            name, w, same, spec = families[j]
            if w > budget:
                break
            nxt = Counter()
            for (e, t), a in dist.items():
                for f, u, b in spec:
                    if e+f <= 2*(budget-w)-4:
                        nxt[e+f, t ^ u] += a*b
            yield from visit(j, budget-w, internal and same, nxt, names+(name,))

    return list(visit(0, F(3), True, Counter({(0, 0): F(1)}), ()))


def exceptional():
    # Twice the E8 roots, then project off A1 or A2. Orthogonal projection
    # subtracts the same vector on each slice, so the distance test is unchanged.
    e = 2*np.eye(8, dtype=np.int64)
    roots = np.array([s*e[i]+t*e[j] for i in range(8) for j in range(i)
                      for s, t in product((-1, 1), repeat=2)] +
                     [v for v in product((-1, 1), repeat=8) if sum(v) % 4 == 0])
    a, b = e[0]-e[1], e[1]-e[2]
    assert len(roots) == 240
    rows = roots[roots@a == 4]
    checks = {}
    for name, vec, scale, off in [('E6', rows[rows@b == 0], 3, 2*a+b),
                                  ('E7', rows, 2, a)]:
        _, norm, internal, spec = next(row for row in types() if row[0] == name)
        gram = (scale*vec-off)@(scale*vec-off).T
        length = int(4*scale**2*norm)
        assert np.all(gram.diagonal() == length)
        size = len(vec)
        adj = (gram == length-4*scale**2).astype(np.int64)
        neg = (gram == -length).astype(np.int64)
        assert np.all(neg.sum(axis=0) == int(internal))
        eye = np.eye(size, dtype=np.int64)
        # Integer polynomial projectors; verify the eigen-equation, the
        # trace (multiplicity), and the action of negation on each summand.
        for val, par, frac in spec:
            p, den = eye, 1
            for other, _, _ in spec:
                if other != val:
                    p = p@(adj-other*eye)
                    den *= val-other
            assert np.array_equal(adj@p, val*p)
            assert F(int(p.trace()), den) == size*frac
            if internal:
                assert np.array_equal(neg@p, (-1)**par*p)
        checks[name] = dict(size=size, degree=int(adj[0].sum()), antipodal=internal)
    return checks


def scalar_checks():
    # Theta_3 = 1+2q+O(q^4); obtain X also from theta_3^8-E4.
    def mul(a, b):
        return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(4)]

    def theta(n):
        return [2**i*comb(n, i) for i in range(4)]

    x = [0, 1, -24, 300]
    assert [a-16*b for a, b in zip(theta(8), mul(x, theta(8)))] == [1, 0, 240, 0]
    x2, x3 = mul(x, x), mul(mul(x, x), x)
    for d, roots, b in product((24, 608, 609, 859, 3452), (0, 100, 1600), (0, 987654)):
        a = 2*d*(d-23)+roots
        p = [int(i == 0)-2*d*x[i]+a*x2[i]-b*x3[i] for i in range(4)]
        assert mul(theta(d), p) == [1, 0, roots,
            4*d*(d*d-69*d+1208)//3+2*(d-24)*roots-b]
    assert F(41, 128)*(F(8, 9)+F(32, 7)) < F(7, 4)
    def gap(d):
        return (4*d*(d*d-69*d+1208)-3*(64*2*d*(d-23)-2*d*4096+64**3)
                -3*d*(d+1)*(d+2))
    assert gap(608) < 0 < gap(609)
    return {d: gap(d) for d in (608, 609, 859, 3452)}


def solve():
    results = table()
    worst = sorted(results, key=lambda row: -row[1])
    assert len(results) == 6414
    assert [(k, v) for k, v in worst if v > F(2, 3)] == [
        (('S12',), F(99, 128)), (('V', 'V', 'V'), F(3, 4)),
        (('E7', 'E7'), F(81, 112)), (('V', 'S8'), F(91, 128)),
        (('A15.4',), F(9, 13))]
    return dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
                types=len(list(types())), cases=len(results),
                exceptional=exceptional(), cubic_gap=scalar_checks(),
                top=[dict(orbit=k, fraction=str(v)) for k, v in worst[:20]])


if __name__ == '__main__':
    assert __debug__
    data = solve()
    print(data)
    Path(__file__).with_suffix('.json').write_text(json.dumps(data, indent=2)+'\n', encoding='utf8')
