"""Exact checks for general two-by-two sign blocks in the second contrast."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import numpy as np

from mixed_tail import off_diagonal, possible_diagonals
from split import eye, masks, equal, tensor, W, X, Z, J, walsh


def symmetric_basis(n):
    i, j = np.triu_indices(n)
    b = eye(n)[i, :, None]*eye(n)[j, None, :]
    return np.maximum(b, b.transpose(0, 2, 1))


def kernel_mod(matrix, prime):
    a = matrix.copy() % prime
    pivots = []
    for col in range(a.shape[1]):
        k = len(pivots)
        hits = np.flatnonzero(a[k:, col])
        if not len(hits):
            continue
        a[[k, k+hits[0]]] = a[[k+hits[0], k]]
        a[k] = a[k]*pow(int(a[k, col]), -1, prime) % prime
        factors = a[:, col].copy()
        factors[k] = 0
        a = (a-factors[:, None]*a[k]) % prime
        pivots.append(col)
    free = np.delete(np.arange(a.shape[1]), pivots)
    span = eye(a.shape[1])[free]
    span[:, pivots] = -a[:len(pivots), free].T % prime
    assert not (matrix@span.T % prime).any()
    return span, free


def sign_lifts(matrix, prime=101):
    # Fix the last free sign, not a pivot variable. Include its opposite later.
    span, free = kernel_mod(matrix, prime)
    assert 0 < len(free) <= 24
    for start in range(0, 1 << (len(free)-1), 8192):
        codes = np.arange(start, min(start+8192, 1 << (len(free)-1)))
        bits = (codes[:, None] >> np.arange(len(free))) & 1
        out = (bits*2-1)@span % prime
        out[out == prime-1] = -1
        out = out[(abs(out) == 1).all(axis=1)]
        yield from out[(out@matrix.T == 0).all(axis=1)]


def parts(h, c):
    a, b, d = h[::2, ::2], h[::2, 1::2], h[1::2, 1::2]
    u, v, p, q = (a+d)//2, (b-b.T)//2, (a-d)//2, (b+b.T)//2
    equal(h, tensor(u, eye(2))+tensor(v, J)+tensor(p, Z)+tensor(q, X))
    equal(c@u, -u@c)
    equal(c@v, v@c)
    equal(c@p, -q@c)
    assert ((abs(u)+abs(p)) == 1).all()
    assert ((abs(v)+abs(q)) == 1).all()
    equal(abs(u), abs(v))
    t = (u+v)//2
    equal(c@t, (c@t).T)
    label = t.sum(axis=0) % 2
    cut = (label[:, None]+label[None, :]) % 2
    equal(abs(u), cut)
    equal((t.sum(axis=1)+t.sum(axis=0)) % 2, np.full(len(t), label.sum() % 2))
    return t, cut, p


def zpart(matrix):
    diff = matrix[..., ::2, ::2]-matrix[..., 1::2, 1::2]
    assert not (diff % 2).any()
    return diff//2


def eight():
    c = sum(masks(2))
    l, e = tensor(c, W), tensor(X, W, eye(2))
    basis = symmetric_basis(8)
    system = (basis@l+l@basis).reshape(len(basis), -1).T
    count = Counter()
    examples, pool, left, right = {}, [], [], []
    d = tensor(Z, W)
    a = tensor(d, W)
    across = abs(tensor(X, W))
    for values in sign_lifts(system):
        h = (values@basis.reshape(len(basis), -1)).reshape(8, 8)
        equal(h, h.T)
        equal(h@l, -l@h)
        t, cut, p = parts(h, c)
        kind = "split" if cut.any() else "mixed"
        count[kind] += 2
        equal(zpart(h@h) % 4, 2*cut)
        equal(abs(p), 1-cut)
        first = zpart(h@a+a@h)
        equal(first, 2*(t@d+d@t.T))
        second = zpart(h@e+e@h) % 2
        equal(second, (cut[0].sum() % 2)*across)
        assert (not (first//2 % 2).any()) == (kind == "mixed")
        pool.append(h)
        left.append(first//2 % 2)
        right.append(second)
        if np.array_equal(h@h, 8*eye(8)):
            count[kind+"Orthogonal"] += 2
        if not (e@h+h@e).any():
            count[kind+"Midpoint"] += 2
        examples.setdefault(kind, h.tolist())
    assert count == {"split": 224, "mixed": 40, "mixedOrthogonal": 40}
    pool = np.array(pool)
    left, right = np.array(left), np.array(right)
    for h in pool:
        assert not (zpart(h@pool+pool@h) % 2).any()
    matches = (left[:, None] == right[None, :]).all(axis=(-2, -1))
    survives = int((matches & matches.T).sum())*4
    assert survives == 40**2
    return dict(free=len(kernel_mod(system, 101)[1]), counts=dict(count), examples=examples,
                orderedPairs=(2*len(pool))**2, afterBothParityTests=survives)


def midpoint_parity(k):
    # The two parts of E P = -P E are independent. Check their full lists separately.
    w = walsh(k)
    m = len(w)
    expected = w.sum(axis=1)//2 % 2
    g = off_diagonal(w)
    f = (g@w)//m
    equal(f@w, g)
    equal(g, -g.transpose(0, 2, 1))
    for axis in (1, 2):
        assert (((f < 0).sum(axis=axis) % 2) == expected).all()
    count = 0
    for a in possible_diagonals(w):
        b = -(w@a@w)//m
        equal(w@a, -b@w)
        ra = ((a < 0).sum(axis=2)+expected) % 2
        rb = ((b < 0).sum(axis=2)+expected) % 2
        assert (ra == ra[:, :1]).all() and (rb == ra[:, :1]).all()
        count += len(a)
    return dict(K=4*m, diagonalPairs=count, crossBlocks=len(f),
                fullSignsWithUniformParity=count*len(f))


def factors(k):
    m = 2**k
    w, c = walsh(k), sum(masks(k))
    C = sum(masks(k+1))
    E = tensor(X, w)
    equal(C, np.block([[c, w], [-w, c]]))
    equal(C@E, -E@C)
    equal(c.T@c, (m-1)*eye(m))
    equal(w.T@w, m*eye(m))
    assert (C.sum(axis=1) % 4 == 3).all()
    return 4*m


if __name__ == "__main__":
    folder = Path(__file__).parent
    record = dict(inputs={s: sha256((folder/s).read_bytes()).hexdigest()
                          for s in ("general_tail.py", "mixed_tail.py", "split.py")},
                  signs=eight(), parity=[midpoint_parity(k) for k in (1, 2, 3)],
                  factors=[factors(k) for k in range(1, 8)],
                  scope="K=8 all compatible signs and pairs; K=8,16,32 parity by independent blocks; "
                        "larger orders only factor identities. General proof in general-tail.md.")
    Path(__file__).with_suffix(".json").write_text(json.dumps(record, indent=2)+"\n", encoding="utf8")
    print(record["signs"]["counts"], record["signs"]["afterBothParityTests"], record["parity"])
