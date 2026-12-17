"""Exhaust the two symmetric last-bit Walsh tiles by integer congruences."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import numpy as np

from split import X, W, R, equal, eye, masks, tensor, walsh


def off_diagonal(w):
    m = len(w)
    # G=P w is skew. Restrict each row by the diagonal and the previous rows.
    rows = np.array(list(product((-1, 1), repeat=m)), dtype=np.int64)@w
    choices = [{} for _ in range(m)]
    for i in range(m):
        for row in rows[rows[:, i] == 0]:
            choices[i].setdefault(tuple(row[:i]), []).append(row)

    def fill(prefix):
        i = len(prefix)
        if i == m:
            yield np.array(prefix)
            return
        for row in choices[i].get(tuple(-v[i] for v in prefix), ()):
            yield from fill(prefix+[row])

    return np.array(list(fill([])))


def subsets(basis):
    start = np.zeros((1, *basis.shape[1:]), dtype=np.int64)
    for v in basis:
        start = np.vstack((start, start+v))
    return start


def possible_diagonals(w):
    m = len(w)
    ix = np.triu_indices(m)
    e = eye(m)
    b = e[ix[0], :, None]*e[ix[1], None, :]
    b = np.maximum(b, b.transpose(0, 2, 1))
    if m <= 4:
        a = 1-2*subsets(b)
        yield a[(abs(w@a@w) == m).all(axis=(1, 2))]
        return
    assert m == 8
    # A = ones - 2 B. Match all 36 upper entries of w B w modulo 8.
    basis = (w@b@w)[:, ix[0], ix[1]]
    left = {}
    for i, key in enumerate((subsets(basis[:18]) % 8).astype(np.uint8)):
        left.setdefault(key.tobytes(), []).append(i)
    right = ((4-subsets(basis[18:])) % 8).astype(np.uint8)
    matches = [i+(j << 18) for j, key in enumerate(right) for i in left.get(key.tobytes(), ())]
    for start in range(0, len(matches), 4096):
        masks_ = np.array(matches[start:start+4096], dtype=np.int64)
        u = (masks_[:, None] >> np.arange(len(b))) & 1
        a = 1-2*(u@b.reshape(len(b), -1)).reshape(-1, m, m)
        assert (abs(w@a@w) == m).all()
        yield a


def run(r):
    m = 2**r
    w, c, C = walsh(r), sum(masks(r)), sum(masks(r+1))
    E = tensor(X, w)
    equal(C, np.block([[c, w], [-w, c]]))
    equal(C@C, -(2*m-1)*eye(2*m))
    equal(C@E, -E@C)
    g = off_diagonal(w)
    equal(g, -g.transpose(0, 2, 1))
    assert (abs(g@w) == m).all()
    lookup = {}
    rhs = (c@g+g@c) % (2*m-1)
    for i, t in enumerate(rhs):
        lookup.setdefault(t.astype(np.uint8).tobytes(), []).append(i)
    def keys(x, p):
        return {t.tobytes() for t in (x % p).astype(np.uint8)}
    partial = {p: set() for p in (3, 5)} if m == 8 else {}
    hits = count = solutions = 0
    example = None
    for block in possible_diagonals(w):
        count += len(block)
        lhs = (c@block@c+m*block) % (2*m-1)
        for p in partial:
            partial[p].update(keys(lhs, p))
        for A, t in zip(block, lhs.astype(np.uint8)):
            for i in lookup.get(t.tobytes(), ()):
                hits += 1
                p = g[i]@w//m
                s = np.block([[A, p], [p.T, -(w@A@w)//m]])
                equal(E@s, -s@E)
                assert (abs(s) == 1).all()
                out = C@s@C
                if not (abs(out) == 2*m-1).all():
                    continue
                other = out//(2*m-1)
                h = tensor((s+other)//2, W)+tensor((s-other)//2, R)
                equal(h, h.T)
                assert (abs(h) == 1).all()
                for v in (tensor(C, W), tensor(E, eye(2))):
                    equal(v@h, -h@v)
                solutions += 1
                if example is None:
                    example = h.tolist()
    return dict(K=4*m, diagonalCount=count, offDiagonalCount=len(g), modulus=2*m-1,
                pairs=count*len(g), residueMatches=hits, fullSigns=solutions, example=example,
                commonKeysByProperFactor={p: len(s & keys(rhs, p)) for p, s in partial.items()})


def boundary():
    # An actual mixed tile matrix satisfying the identity layer but not the midpoint.
    b = np.array([[0, 0, 0, 1], [0, 0, 0, -1], [0, 0, 0, 1], [1, -1, 1, 0]])
    d = np.array([[1, 1, -1, 0], [1, 1, 1, 0], [-1, 1, 1, 0], [0, 0, 0, -1]])
    h = tensor(b, W)+tensor(d, R)
    L, e = tensor(sum(masks(2)), W), tensor(X, W, eye(2))
    assert (abs(h) == 1).all()
    equal(h, h.T)
    equal(h@h, 8*eye(8))
    equal(h@L, -L@h)
    energy = int(((h@e+e@h)**2).sum())
    assert energy == 384
    return dict(K=8, identityDefect=0, midpointAnticommutatorSquared=energy)


if __name__ == "__main__":
    folder = Path(__file__).parent
    out = dict(inputs={s: sha256((folder/s).read_bytes()).hexdigest()
                       for s in ("mixed_tail.py", "split.py")},
               boundary=boundary(), finite=[run(r) for r in (1, 2, 3)],
               scope="Symmetric full sign matrices with last blocks in {W,-W,R,-R}, "
                     "anticommuting with L and e. No individual orthogonality assumed.")
    Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2)+"\n", encoding="utf8")
    print([{k: v for k, v in item.items() if k != "example"} for item in out["finite"]])
