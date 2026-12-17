"""Exact integer checks for amplifier.md and split.md. No large dense array is assumed."""
from functools import reduce
from itertools import combinations
from pathlib import Path
import hashlib
import json
import numpy as np


def eye(n):
    return np.eye(n, dtype=np.int64)


def tensor(*args):
    return reduce(np.kron, args, np.ones((1, 1), dtype=np.int64))


def equal(a, b):
    assert np.array_equal(a, b)


W = np.array([[1, 1], [1, -1]], dtype=np.int64)
I = eye(2)
Z = np.diag([1, -1]).astype(np.int64)
X = np.fliplr(I)
J = Z @ X
R = J @ W


def walsh(k):
    return tensor(*([W]*k))


def masks(k):
    return [tensor(eye(2**(k-1-j)), J, walsh(j)) for j in range(k)]


def amplifier(p, k, b):
    g, t = 2**k, 4*p
    ip, jp = eye(p), np.ones((p, p), dtype=np.int64)
    sq = {i*i % p for i in range(1, p)}
    u = np.array([[0 if i == j else 1 if (i-j) % p in sq else -1
                   for j in range(p)] for i in range(p)], dtype=np.int64)
    equal(u @ u, p*ip-jp)
    f = [np.outer(x, x) for x in walsh(2)]
    q = [tensor(x, jp) for x in f]
    h = f[3]-2*eye(4)
    a = -tensor(f[2], jp-ip)+tensor(h, ip)
    block_b = tensor(f[0], ip-u)
    c = -tensor(f[0], u)+tensor(h, ip)
    small = a@a+block_b@block_b+2*(c@c)
    target = 12*eye(t)+4*(3*p+1)*tensor(f[0], ip)-12*q[0]+4*(p-1)*q[2]
    equal(small, target)
    s0, s1 = masks(2)
    terms = [eye(g), *masks(k)]
    d = sum((x for i, x in enumerate(terms)
             if b == g or (i and b >> (i-1) & 1)), np.zeros_like(terms[0]))
    e = sum(terms)-d
    v = (tensor(d, eye(4), a)+tensor(d, s0, block_b)
         +tensor(d, s1, c)+tensor(e, walsh(2), q[2]))
    assert (abs(v) == 1).all()
    gram = b*target+4*(g-b)*t*q[2]
    equal(v@v.T, tensor(eye(4*g), gram))
    for j, cost in enumerate((28, 12)):
        equal(gram@q[j], cost*b*q[j])
    return dict(P=p, g=g, b=b, order=len(v), special=[28*b, 12*b])


def young():
    # Young, extended version, Lemma 6. Coordinates in the printed order.
    x = np.arange(16)[:, None] >> np.arange(3, -1, -1) & 1
    a, b, c, d = x.T
    def matrix(rows, phase):
        m = np.array([[int(v) for v in row] for row in rows])
        return (-1)**((x@m@x.T+phase[:, None]+phase) % 2)
    e = walsh(4)
    f = matrix(["0011", "0111", "1100", "1101"], b+a*b+b*d+c*d)
    g = matrix(["1011", "0111", "1110", "1101"], a*b+a*c+b*d+c*d)
    for v in (e, f, g):
        equal(v, v.T)
        equal(v@v, 16*eye(16))
        equal(e@v, v@e)
    equal(f@g, -g@f)
    return e, f, g


def seed():
    w = walsh(3)
    a, b, c = (np.arange(8)[:, None] >> np.arange(3) & 1).T
    # Read bit zero first. The two signs are interchanged by Walsh conjugation.
    v = (-1)**(a+a*b+b*c)
    h = w*np.outer(v, v)
    h2 = w@h@w//8
    equal(w@h, h2@w)
    equal(h@h2, -h2@h)
    for m in (h, h2):
        assert (abs(m) == 1).all()
        equal(m, m.T)
        equal(m@m, 8*eye(8))
    a, b = (h+h2)//2, (h-h2)//2
    equal(abs(a)+abs(b), np.ones_like(a))
    equal(a@b, -b@a)
    equal(a@w, w@a)
    equal(b@w, -w@b)
    equal(a@a, 4*eye(8))
    equal(b@b, 4*eye(8))
    zx, xz = tensor(Z, X), tensor(X, Z)
    local = [eye(4), zx+xz, zx-xz]
    tail = [w, a, b]
    parts = [tensor(m, t) for m, t in zip(local, tail)]
    for m in parts:
        equal(m, m.T)
        equal(m@walsh(5), walsh(5)@m)
    equal(sum(abs(m) for m in parts)+tensor(abs(J), abs(J), abs(w)), np.ones((32, 32)))
    equal(sum(m@m for m in parts), 24*eye(32))
    e, f, g = young()
    # One pair of marked bits. Only the first two words need a sign correction.
    dense = tensor(parts[0], f)+tensor(parts[1], g)+tensor(parts[2], e)
    equal(dense@dense.T, 384*eye(512))
    equal(dense@walsh(9), walsh(9)@dense)
    assert abs(dense).max() == 1
    return local, tail, (e, f, g)


def phase(word, other):
    sign = 1
    for a, b in zip(word, other, strict=True):
        ab, ba = a@b, b@a
        if not ab.any() and not ba.any():
            return 0
        if not np.array_equal(ab, ba):
            equal(ab, -ba)
            sign *= -1
    return sign


def split(r, data):
    assert r >= 2 and r % 2 == 0
    local, tail, (e, f, g) = data
    n = r//2
    words = []
    for i in range(n):
        for m, t in zip(local, tail):
            words.append([tensor(J, J)]*i+[m]+[walsh(2)]*(n-i-1)+[t])
    tags = [[e]*len(words) for _ in words]
    for i, a in enumerate(words):
        tags[i][i] = f
        for j in range(i+1, len(words)):
            if phase(a, words[j]) == 1:
                tags[j][i] = g
    tagged = [a+b for a, b in zip(words, tags)]
    wh = [walsh(2)]*n+[walsh(3)]+[e]*len(words)
    for a in tagged:
        assert phase(a, wh) == 1
    pairs = list(combinations(tagged, 2))
    assert all(phase(a, b) in (0, -1) for a, b in pairs)
    # The common spectator bits are full Walsh factors for the complement.
    for a, b in combinations(words, 2):
        assert any(not (x*y).any() for x, y in zip(a, b))
    assert all(any(not (x*abs(tensor(J, J))).any() for x in a[:n]) for a in words)
    assert sum(3*4**i for i in range(n))+1 == 2**r
    bits = 2*r+3+4*len(words)
    sparse = [J, R]*r+[W]*(bits-2*r)
    assert phase(sparse, [W]*bits) == 1
    for i in range(bits):
        assert phase(sparse, [I]*i+[J]+[W]*(bits-1-i)) == -1
    return dict(r=r, prefixBits=bits, sparseWeight=2**(bits-r),
                otherWeight=2**bits-2**(bits-r), crossPairs=len(pairs),
                tagCorrections=sum(v is g for row in tags for v in row),
                checkedBinaryMasks=bits)


if __name__ == "__main__":
    data = seed()
    out = dict(sourceSHA256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               direct=[amplifier(p, k, b) for p, k in ((5, 2), (13, 1), (17, 0))
                       for b in range(2**k+1)],
               seed=dict(order=8, localOrder=32, taggedOrder=512, taggedWeight=384),
               factored=[split(r, data) for r in (2, 4, 6, 8, 12, 16, 32)],
               scope="Dense amplifier and one marked pair; remaining masks by tensor factors only.")
    Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2)+"\n", encoding="utf8")
    print(len(out["direct"]), "amplifiers,", len(out["factored"]), "splits passed")
