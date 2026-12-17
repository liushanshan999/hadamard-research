"""List sign directions in the orthogonal complement by exact pivot interpolation."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import lcm, prod
from pathlib import Path
import json


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def columns(a):
    return list(zip(*a, strict=True))


def valid(a):
    n = len(a[0])
    return all(len(v) == n and all(abs(x) == 1 for x in v) for v in a) and all(
        dot(u, v) == 0 for u, v in combinations(a, 2))


def canonical(v):
    return tuple(int(v[0]*x) for x in v)


def directions(a, check=True):
    """Input is a nonempty partial sign matrix with 1 to 15 missing rows."""
    n = len(a[0])
    r = n-len(a)
    if not 1 <= r <= 15 or n % 4 or (check and not valid(a)):
        raise ValueError('Expected orthogonal sign rows of positive deficiency at most 15')
    cols = columns(a)
    # A diagonal zero in the positive semidefinite residual means the entire
    # corresponding column vanishes. Use only pivots with positive diagonal.
    basis = []
    pivots = []
    for j in range(n):
        diag = n-len(a)-sum(b[j]*b[j]/b[t] for t, b in zip(pivots, basis))
        if not diag:
            continue
        assert diag > 0
        b = [Fraction(n*(j == i)-dot(cols[j], v)) for i, v in enumerate(cols)]
        for t, w in zip(pivots, basis):
            ratio = b[t]/w[t]
            b = [x-ratio*y for x, y in zip(b, w)]
        assert b[j] == diag
        pivots.append(j)
        basis.append(b)
        if len(pivots) == r:
            break
    assert len(pivots) == r
    for i in reversed(range(r)):
        t = pivots[i]
        basis[i] = [x/basis[i][t] for x in basis[i]]
        for j in range(i):
            ratio = basis[j][t]
            basis[j] = [v-ratio*x for v, x in zip(basis[j], basis[i])]
    forms = []
    for row in columns(basis):
        den = lcm(*(x.denominator for x in row))
        forms.append((tuple(int(x*den) for x in row), den))
    out = set()
    for tail in product((-1, 1), repeat=r-1):
        w = (1,)+tail
        y = []
        for row, den in forms:
            x = dot(row, w)
            if abs(x) != den:
                break
            y.append(x//den)
        else:
            out.add(canonical(y))
    return sorted(out)


def paley(q):
    squares = {i*i % q for i in range(1, q)}
    h = [(1,)*(q+1)]+[(1,)+tuple(1 if (x-y) % q in squares else -1
                                     for y in range(q)) for x in range(q)]
    assert valid(h)
    return h


def extension(rows, size):
    if not size:
        return []
    for i, x in enumerate(rows):
        if len(rows)-i < size:
            break
        tail = extension([v for v in rows[i+1:] if not dot(x, v)], size-1)
        if tail is not None:
            return [x]+tail
    return None


def test():
    cases = []
    for q in (11, 19, 43, 107):
        h = paley(q)
        for r in range(1, min(13, q+1)):
            a = h[:-r]
            found = directions(a)
            assert set(map(canonical, h[-r:])) <= set(found)
            if q == 11:
                brute = {(1,)+v for v in product((-1, 1), repeat=q)
                         if all(not dot(w, (1,)+v) for w in a)}
                assert brute == set(found)
            if r == 8:
                assert len(set(map(prod, columns(a)))) == 2
            cases.append(dict(n=q+1, deficit=r, directions=len(found),
                              all_orthogonal=valid(found), exhaustive_cube=q == 11))
    # Each Walsh column is repeated three times. Its row product is constant.
    bad = [tuple(x for v in row for x in (v,)*3) for row in
           ((1, 1, 1, 1), (1, -1, 1, -1), (1, 1, -1, -1), (1, -1, -1, 1))]
    assert valid(bad) and set(map(prod, columns(bad))) == {1}
    assert directions(bad) == []
    assert not any(all(not dot(w, (1,)+v) for w in bad)
                   for v in product((-1, 1), repeat=11))
    # A single deleted row exposes a choice: this triple has both kinds of extension.
    triple = bad[:-1]
    new = directions(triple)
    extensions = {len(set(map(prod, columns(triple+[x])))) for x in new}
    assert extensions == {1, 2}
    certificates = []
    for x in new:
        p = triple+[x]
        rows = directions(p)
        constant = len(set(map(prod, columns(p)))) == 1
        assert constant == (not rows)
        fill = extension(rows, 8)
        assert constant or (fill is not None and valid(p+fill))
        certificates.append(dict(row=x, constant=constant, directions=len(rows)))
    small = [r for r in range(1, 16) if 4**(r-1)*863**2 > r**r]
    assert small == list(range(1, 12))
    bounds = [Fraction((k+1)**(k-1), k**k) for k in range(1, 13)]
    bounds[0] = Fraction(11, 12)
    cap = [Fraction(1)]
    for r in range(1, 13):
        cap.append(max(cap[r-k]*bounds[k-1] for k in range(1, r+1)))
    limit = max(cap[12-k]*bounds[k-1] for k in range(2, 13))*12**12/4**11
    assert 817**2 < limit == Fraction(700310464227, 1048576) < 818**2
    return dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
                orders=cases, blocked=bad, extensions=certificates, basic_bound=small,
                refined_square_limit=str(limit), unique3452=small+[12])


if __name__ == '__main__':
    assert __debug__
    data = test()
    Path(__file__).with_suffix('.json').write_text(json.dumps(data, indent=2)+'\n', encoding='utf8')
    print(len(data['orders']), len(data['extensions']), data['unique3452'])
