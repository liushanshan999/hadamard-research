"""Test a Singer cycle and its fivefold multiplier on width 124 frames."""
from hashlib import sha256
from itertools import permutations, product
from pathlib import Path
import json
import numpy as np


W = np.array([[-2,-3,-3,-3],[-3,2,3,-3],[-3,-3,2,3],[-3,3,-3,2]], dtype=np.int64)
H = np.array([[-1,-1,-1,-1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]], dtype=np.int64)
shifts = [0, 1, 3, 9, 27, 19, 26]


def seeds():
    coset = [next(k for k in range(6) if pow(i*pow(3, -k, 31), 5, 31) == 1)
             for i in range(1, 31)]
    assert [next(i for i in range(1, 31) if i == 3**k % 31) for k in range(6)] == shifts[1:]
    v = np.array([[1]+[x[j] for j in coset]+[-1] for x in product((-1, 1), repeat=6)
                  if sum(x) == 0], dtype=np.int64)
    assert len(v) == 20 and not v.sum(axis=1).any()
    return v


def shift(v, t):
    return np.concatenate([np.roll(v[..., :-1], -t, axis=-1), v[..., -1:]], axis=-1)


def basis(words):
    inner = np.stack([(words*shift(words, t)).sum(axis=1) for t in shifts[1:4]], axis=1)
    choices = np.indices((20,)*4).reshape(4, -1).T
    keep = (inner[choices].sum(axis=1) == 0).all(axis=1)
    return choices[keep]


def compatible(w, labels, block, reps):
    target = 2*w.shape[1]
    assert 4*4*abs(block).max()*w.shape[1] < 2**15 and reps[0] == 0
    transformed = np.einsum('ij,bjk->bik', block, w[labels])
    valid = np.zeros((len(labels), len(labels)), dtype=bool)
    for start in range(0, len(labels), 256):
        end = min(start+256, len(labels))
        scores = np.zeros((end-start, len(labels)), dtype=np.int16)
        for i in range(4):
            table = w@transformed[:, i].T
            scores += table[labels[start:end, i]].astype(np.int16)
        u, v = np.where(abs(scores) == target)
        u += start
        for t in reps[1:]:
            if not len(u):
                break
            total = np.zeros(len(u), dtype=np.int64)
            for i in range(4):
                table = shift(w, t)@transformed[:, i].T
                total += table[labels[u, i], v]
            passed = abs(total) == target
            u, v = u[passed], v[passed]
        valid[u, v] = True
    return valid


def canonical(block):
    return min(tuple(sorted(tuple(map(int, col)) for col in (s*block[list(order)]).T))
               for s in (-1, 1) for order in permutations(range(4)))


def small():
    from border12 import Q, fixed_frame, row_frame
    c, d, _, k = fixed_frame()
    u, v = row_frame(1)@c, row_frame(1)@d
    w = np.array([list(x)+[-1] for x in product((-1, 1), repeat=3) if sum(x) == 1])
    labels = np.indices((3,)*4).reshape(4, -1).T
    hits = 0
    for i, j in product(range(4), repeat=2):
        x = u[:, i].reshape(4, 4)[:, [1, 2, 3, 0]]
        y = v[:, j].reshape(4, 4)[:, [1, 2, 3, 0]]
        assert int((x*(Q.T@y)).sum()) == -8*k[i, j]
        a, b = -x[:, -1], -y[:, -1]
        rows = [int(np.where((w == z).all(axis=1))[0][0]) for z in x*a[:, None]]
        cols = [int(np.where((w == z).all(axis=1))[0][0]) for z in y*b[:, None]]
        found = compatible(w, labels, a[:, None]*Q.T*b[None, :], [0, 1, 2])
        assert found[(labels == rows).all(axis=1)][:, (labels == cols).all(axis=1)].item()
        hits += 1
    return hits


def test():
    assert __debug__
    w = seeds()
    labels = basis(w)
    assert len(labels) == 7744
    assert np.array_equal(W@W.T, 31*np.eye(4))
    assert np.array_equal(H@H.T, 4*np.eye(4))
    signatures = {canonical(H[:, 0, None]*W.T*H[None, :, i]) for i in [0, 1]}
    counts = {}
    for x, y in product(product((-1, 1), repeat=4), repeat=2):
        block = np.array(x)[:, None]*W.T*np.array(y)[None, :]
        dc = int(abs(block.sum()))
        counts[dc] = counts.get(dc, 0)+1
        if dc % 20 in (2, 18):
            assert canonical(block) in signatures
    rows = []
    for i, j in [(0, 0), (0, 1)]:
        mat = compatible(w, labels, H[:, i, None]*W.T*H[None, :, j], shifts)
        u, v = np.where(mat)
        for left, right in zip(u[:20], v[:20]):
            x, y = w[labels[left]]*H[:, i, None], w[labels[right]]*H[:, j, None]
            assert all(abs(int((shift(x, t)*(W.T@y)).sum())) == 64 for t in range(31))
        rows.append(dict(first=i, second=j, edge_count=len(u), active_left=len(set(u)),
                         active_right=len(set(v)), dc=int(H[:, i]@W.T@H[:, j])))
        print(rows[-1], flush=True)
    assert all(not row['edge_count'] for row in rows)
    return dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
                small_pairs=small(), parity_cases=counts, frame_seeds=len(labels), cases=rows)


if __name__ == '__main__':
    data = test()
    Path(__file__).with_suffix('.json').write_text(json.dumps(data, indent=2)+'\n', encoding='utf8')
