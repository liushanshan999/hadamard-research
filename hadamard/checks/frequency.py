"""Exact sign lift at z=i and at zero lag, not a full Gram construction."""
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import numpy as np

from quarters import factors, spectra
from split import I, J, R, W, X, Z, equal, eye, masks, tensor, walsh


def squares(n, weights):
    """Return an exact short representation, using larger coordinates first."""
    if len(weights) == 1:
        a = isqrt(n//weights[0])
        return [a] if weights[0]*a*a == n else None
    for a in range(isqrt(n//weights[0]), -1, -1):
        tail = squares(n-weights[0]*a*a, weights[1:])
        if tail is not None:
            return [a, *tail]
    return None


def top(n):
    # The small odd lengths also need the l1 bound, not just the norm.
    small = {1: [1, 0, 0, 0], 3: [1, 2, 0, 0], 5: [2, 0, 2, 0],
             7: [2, 2, 2, 0], 9: [3, 0, 0, 0], 11: [3, 2, 0, 0],
             13: [3, 0, 4, 0]}
    if n in small:
        return small[n]
    a, b, c, d = squares(n, [1]*4)
    return [a, c+d, 2*b, 2*(c-d)]


def vectors(k, r, y, z):
    if k >= 10:
        slope = top(r)+[0]*4
        fixed = [0]*4+[4*v for v in top(y)]
        line = top(z)+[0]*4
    else:
        # Short certificates only for the tested smaller parameters.
        def three(n):
            a, b, c = squares(n, [1, 1, 2])
            return [a, 2*c, 2*b, 0, 0, 0]
        a, b, c = squares(y, [1]*3)
        fixed = [0, 0, 0, 2*(a+b), 4*c, 4*(a-b)]
        slope, line = three(r), three(z)
    assert len(slope) <= k-2
    for n, v in ((y, fixed), (r, slope), (z, line)):
        assert sum(map(abs, v)) <= n
        assert sum(a*a*2**(k-1-h) for h, a in enumerate(v)) == 2**(k-1)*n
    for v in (slope, line):
        assert all(not a*b for a, b in zip(fixed, v, strict=True))
    return dict(fixed=fixed, slope=slope, line=line)


def margins(u, x, y0, y1, Y):
    a = u-y1
    b = Y-x-a
    t = [[0, y1, a, 0], [y0, 0, b, Y-x], [0, 0, 0, x], [0, 0, x, 0]]
    assert min(map(min, t)) >= 0
    assert list(map(sum, t)) == [u, u, x, x]
    assert list(map(sum, zip(*t))) == [y0, y1, Y, Y]
    return t


def certificate(case):
    K, p, z = (case[key] for key in ("K", "P", "z"))
    k = K.bit_length()-1
    rows = list(map(sum, case["pairedTable"]))
    cols = list(map(sum, zip(*case["pairedTable"])))
    assert K == 2**k and rows[::2] == rows[1::2] and cols[2] == cols[3]
    t = margins(rows[0], rows[2], *cols[:3])
    assert case["q"] == 1+4*(sum(rows)+2*z)
    cv, av = spectra(K, p)
    coeffs = []
    for g, (r, y) in enumerate(zip(rows, cols)):
        l = z if g >= 2 else 0
        coeffs.append(vectors(k, r, y, l))
        assert 4*(cv[g]+32*K*(y+p*r)) == case["contrasts"][g]
        assert 4*(av[g]+32*K*(y+p*p*l)) == case["lines"][g]
    return dict(K=K, P=p, z=z, q=case["q"], table=t, coefficients=coeffs,
                allEightScalarTargets=True)


def parts(k, g, h):
    if not g and not h:
        return X, walsh(k-1)
    return tensor(Z if g % 2 and h else I, eye(2**h)), tensor(R, walsh(k-2-h))


def lift(k, g, h):
    prefix, tail = parts(k, g, h)
    c = sum(masks(h+1))
    return [tensor((eye(len(c))+sign*c)@prefix, tail) for sign in (1, -1)]


def conjugator(k):
    return tensor((I+Z)//2, eye(2**(k-1)))+tensor((I-Z)//2, J, eye(2**(k-3)), J)


def quartet():
    # Rows encoded with the most significant bit first; a set bit means +1.
    seed = np.array([[128, 42, 100, 7, 73, 49, 82, 28],
                     [173, 49, 227, 73, 155, 128, 42, 248],
                     [182, 7, 173, 128, 42, 227, 206, 100],
                     [155, 28, 42, 206, 248, 82, 182, 128]], dtype=np.int64)
    a = 2*((seed[:, :, None] >> np.arange(7, -1, -1)) & 1)-1
    equal(sum(a), 4*tensor(eye(4), R))
    c = sum(masks(3))
    for h in a:
        equal(h, h.T)
        equal(h@h, 8*eye(8))
        equal(h@c, -c@h)
    return a


def test_axes(k):
    K = 2**k
    (lo, hi, n, a, b, d, e, f), _ = factors(k)
    terms = [[lo, hi, tensor(eye(K//2), J), a, b], [n, a, d], [lo, hi, a, e], [n, a, f]]
    q = conjugator(k)
    equal(q, q.T)
    equal(q@q, eye(K))
    for src, dst in ((lo+hi, n), (a, a), (e, -f), (tensor(X, walsh(k-1)), d)):
        equal(q@src@q, dst)
    if k >= 4:
        equal(sum(tensor(h, walsh(k-3)) for h in quartet()), 4*tensor(*parts(k, 2, 1)))
    for g in range(4):
        axes = []
        for h in range(k-2):
            v = tensor(*parts(k, g, h))
            if g == 2:
                equal(q@v@q, tensor(*parts(k, 3, h)))
            equal(v, v.T)
            equal(v@v, 2**(k-1-h)*eye(K))
            for w in terms[g]+axes:
                equal(v@w, -w@v)
            axes.append(v)
            lhs, rhs = lift(k, g, h)
            if g == 2:
                assert not np.array_equal(lhs, lhs.T) and not np.array_equal(rhs, rhs.T)
            equal(lhs+rhs, 2*v)
            for H in (lhs, rhs):
                assert (abs(H) == 1).all()
                equal(H@H.T, K*eye(K))
    return dict(K=K, axes=4*(k-2), liftedSigns=8*(k-2))


def slots(k, g, n, coeffs):
    for h, a in enumerate(coeffs):
        if a:
            pair = lift(k, g, h)
            for _ in range(abs(a)):
                for H in pair:
                    yield H if a > 0 else -H
    for _ in range(n-sum(map(abs, coeffs))):
        yield walsh(k)
        yield -walsh(k)


def gram(poly, delay):
    # Coefficient of z^delay, z^(2q)=-1. Batched integer products.
    shifted = np.roll(poly, delay, axis=0)
    shifted[:delay] *= -1
    return (poly@shifted.transpose(0, 2, 1)).sum(axis=0)


def value_at_i(poly):
    return [poly[j::4].sum(axis=0)-poly[j+2::4].sum(axis=0) for j in (0, 1)]


def mass(a):
    return int((a*a).sum())


def tail_energy(fixed, slope, defects, k, p):
    # Average over the two contrasts. Work over Z[u]/(u^2-p).
    m, q = 2**(k-2), len(fixed)//2
    C, E = sum(masks(k-1)), tensor(X, walsh(k-2))
    c, w = sum(masks(k-2)), walsh(k-2)
    equal(C+E, np.block([[c, 2*w], [0*c, c]]))
    F = projected = exact = active = 0
    for t, pair in enumerate(defects, 1):
        exact += mass(pair[0])+p*mass(pair[1])
        if t >= q:
            continue
        active += int(bool(fixed[t].any() or slope[t].any()))
        for i, poly in enumerate((fixed, slope)):
            h = poly[t, ::2, ::2]
            equal(poly[t], tensor(h, W))
            dc, de = C@h.T+h@C, E@h.T+h@E
            # Recover the I and W projections directly from the actual lag matrices.
            lag = pair[i]
            reflected = defects[q-t-1][1-i]
            skew, sym = lag-lag.T, reflected+reflected.T
            equal(skew[::2, ::2]+skew[1::2, 1::2], -8*dc)
            equal(sym[::2, 1::2], 4*(p if i else 1)*de)
            a, b = h[:m, :m], h[:m, m:]
            equal((dc+de)[:m, :m], c@a.T+a@c+2*w@b.T)
            for r in (slice(0, m), slice(m, 2*m)):
                assert mass(h[r, r]) == mass(b)
            assert mass(h) == 4*mass(b)
            assert (2*m-1)*(mass(dc)+mass(de)) >= 2*mass(b)
            weight = p if i else 1
            F += weight*mass(b)
            projected += weight*(mass(dc)+2*p*mass(de))
    # Squared Frobenius norms divided by the shift order 2q.
    assert exact >= 16*projected and (2*m-1)*projected >= 2*F > 0
    return dict(activePairs=active, blockMass=F, numerator=32*F, denominator=2*m-1,
                projectionEnergy=16*projected, actualEnergy=exact)


def compatible(k):
    (lo, hi, n, a, b, _, _, _), _ = factors(k)
    D = tensor(X, walsh(k-1))
    q = conjugator(k)
    h0 = [b+D, b-D]
    h1 = [tensor(h, walsh(k-3)) for h in quartet()]
    hD = [D+a, D-a]
    H = walsh(k)
    def turn(group, matrices):
        result = []
        for m in matrices:
            h = q@m@q if group % 2 else m
            equal(h.T, h)
            equal(h@h, 2**k*eye(2**k))
            assert (abs(h) == 1).all()
            for s in [[lo, hi, tensor(eye(2**(k-1)), J)], [n], [lo+hi], [n]][group]:
                equal(s@h, -h@s)
            result.append(h)
        return result
    fixed = [hD, h0*2+[H, -H]*2, h1, h1]
    slope = [h0*2+[H, -H]*3, h1, h0, h0]
    line = [[], [], h0, h0]
    streams = {(g, name): iter(turn(g, seq[g])) for g in range(4)
               for name, seq in (("fixed", fixed), ("slope", slope), ("line", line))}
    return streams, [turn(g, [H])[0] for g in range(4)]


def direct(corrected):
    # A small diagnostic with the same masks, not the prime-triple margins.
    k, K, p, z = 4, 16, 5, 1
    if corrected:
        rows, cols = [5, 2, 1, 1], [1, 4, 2, 2]
        pairs = [(0, 1)]*4+[(0, 2), (1, 3), (1, 3), (2, 0), (3, 2)]
        streams, blind = compatible(k)
    else:
        rows, cols = [2, 2, 1, 1], [1, 1, 2, 2]
        pairs = [(g, g ^ 2) for g in range(4) for _ in range(rows[g])]
        blind = [tensor(Z@W, walsh(k-1))]*4
        streams = {}
        for g in range(4):
            for name, n in (("slope", rows[g]), ("fixed", cols[g]), ("line", z if g >= 2 else 0)):
                streams[g, name] = slots(k, g, n, [1, 0] if n == 1 else [0, n])
    letters = [pair for pair in pairs for _ in range(2)]
    letters += [(g, g) for g in (2, 3) for _ in range(2*z)]
    q = 1+2*len(letters)
    poly = np.zeros((4, 3, 2*q, K, K), dtype=np.int64)
    for j, (g, h) in enumerate(letters, 1):
        jobs = [(g, 2, "line")] if g == h else [(g, 1, "slope"), (h, 0, "fixed")]
        for group, index, name in jobs:
            H = next(streams[group, name])
            # q=1 mod 4. Exactly one skew pair is visible at i.
            visible = (-1)**(j//2)*H
            left, right = (visible, blind[group]) if j % 2 else (blind[group], visible)
            poly[group, index, [j, 2*q-j]] = 2*left
            poly[group, index, [q-j, q+j]] = 2*right
    assert all(next(it, None) is None for it in streams.values())
    # Recover actual sign entries for every external exponent in the original basis.
    ip = eye(p)
    jp = np.ones_like(ip)
    u = np.array([[0 if i == j else 1 if (i-j) % p in (1, 4) else -1
                   for j in range(p)] for i in range(p)], dtype=np.int64)
    fi = [np.outer(v, v) for v in walsh(2)]
    for t in range(1, 2*q):
        if t != q:
            m = sum(tensor(poly[g, j, t], fi[g], v) for g in range(4)
                    for j, v in enumerate((ip, u, jp)) if poly[g, j, t].any())
            assert (abs(m) == 2).all()
    (lo, hi, N, a, b, d, e, f), _ = factors(k)
    A, L, E = tensor(eye(K//2), J), lo+hi, eye(K)
    # Constant, Paley and all-ones polynomial coefficients, divided by two.
    poly[:, 0, 0] = [-E+2*A-L, E+N, L, N]
    poly[:, 1, 0] = [2*(-A+lo-hi), 0*E, E, -E]
    poly[:, 2, 0] = [0*E, 0*E, E, E]
    poly[:, 0, q] = [-a, a+2*d, a, a]
    poly[:, 1, q] = [2*b, 0*E, 2*e, 2*f]
    cv, av = spectra(K, p)
    maxima = []
    skew = []
    for g, (fixed, slope, line) in enumerate(poly):
        for is_line in (False, True):
            x = fixed+p*line if is_line else fixed
            y = 0*slope if is_line else slope
            target = (av[g]+32*K*(cols[g]+p*p*(z if g >= 2 else 0)) if is_line
                      else cv[g]+32*K*(cols[g]+p*rows[g]))
            a0, a1 = value_at_i(x)
            b0, b1 = value_at_i(y)
            def test(t):
                xx, yy = gram(x, t), gram(y, t)
                return xx+p*yy, gram(x+y, t)-xx-yy
            x0, y0 = test(0)
            equal(x0, target*E)
            equal(y0, 0*E)
            def re(s, t):
                return s@s.T+t@t.T
            def im(s, t):
                return t@s.T-s@t.T
            for fn, expected in ((re, target*E), (im, 0*E)):
                xx, yy = fn(a0, a1), fn(b0, b1)
                equal(xx+p*yy, expected)
                equal(fn(a0+b0, a1+b1), xx+yy)
            defects = [test(t) for t in range(1, 2*q)]
            if g == 2 and not is_line:
                tail = tail_energy(x, y, defects, k, p)
            maxima.append([int(max(abs(v).max() for v in pair)) for pair in defects])
            skew.append(int(max(abs(v-v.T).max() for pair in defects for v in pair)))
    assert max(maxima[4]) > 0
    assert (max(skew) == 0) == corrected
    return dict(K=K, P=p, q=q, order=2*q*K*4*p, externalExponents=2*q-2,
                rows=rows, columns=cols, twiceSkewMax=skew,
                zeroLagDefect=0, atImaginaryUnitDefect=0, otherLags=2*q-1,
                maxOtherLagByGroupContrastThenLine=[max(v) for v in maxima],
                groupTwoContrastNonzeroDelays=[t for t, v in enumerate(maxima[4], 1) if v],
                groupTwoTail=tail, fullGram=False)


if __name__ == "__main__":
    folder = Path(__file__).parent
    cases = json.loads((folder/"ledger.json").read_text(encoding="utf8"))["examples"]
    for n in range(1, 15, 2):
        coeffs = top(n)
        assert sum(a*a*b for a, b in zip(coeffs, (8, 4, 2, 1))) == 8*n
        assert sum(map(abs, coeffs)) <= n
    report = dict(inputs={s: sha256((folder/s).read_bytes()).hexdigest()
                          for s in ("frequency.py", "quarters.py", "split.py", "ledger.json")},
                  factors=[test_axes(k) for k in range(3, 9)],
                  ledger=[certificate(case) for case in cases if case["K"] >= 256],
                  initial=direct(False), direct=direct(True),
                  scope="Zero lag and z=i. The second example also cancels all identity crosses. "
                        "Both fail the full Gram. Ledger examples check vectors, not dense arrays.")
    Path(__file__).with_suffix(".json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf8")
    print(report["factors"], [r["K"] for r in report["ledger"]], report["direct"])
