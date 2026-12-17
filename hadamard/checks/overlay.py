"""Two independent partitions on the same skew slots, without the midpoint core."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import numpy as np

from split import I, X, Z, J, eye, equal, tensor, walsh


def letters(length):
    return {0: (), 1: ((1,),), 2: ((1,), (1,)), 4: ((1, 1), (1, -1))}[length]


def partition(lengths, shift, mid):
    a = 1
    result = []
    for length in lengths:
        group = []
        for word in letters(length):
            f = sum(v*np.linalg.matrix_power(shift, a+i) for i, v in enumerate(word))
            group.extend((f-f.T, mid@(f+f.T)))
            a += len(word)
        for h in group:
            equal(h.T, -h)
        equal(sum((v@v.T for v in group), np.zeros_like(shift)), 4*length*eye(len(shift)))
        result.append(group)
    equal(sum(abs(v) for group in result for v in group)+eye(len(shift))+abs(mid),
          np.ones_like(shift))
    return result


def check(rows, cols):
    assert sum(rows) == sum(cols)
    q, K, P = 1+2*sum(rows), 4, 5
    shift = np.roll(eye(2*q), 1, axis=0)
    shift[0, -1] = -1
    mid = np.linalg.matrix_power(shift, q)
    off, diag = [partition(v, shift, mid) for v in (rows, cols)]
    mates = [v@walsh(2) for v in (eye(4), tensor(J, I), tensor(Z, J), tensor(X, J))]
    for a, b in combinations(mates, 2):
        equal(a@b.T, -b@a.T)
    ip, jp = eye(P), np.ones((P, P), dtype=np.int64)
    u = np.array([[0 if i == j else 1 if (i-j) % P in (1, 4) else -1
                   for j in range(P)] for i in range(P)], dtype=np.int64)
    equal(u@u, P*ip-jp)
    h = 2*q*K
    v = np.zeros((h*4*P, h*4*P), dtype=np.int64)
    target = np.zeros((4*P, 4*P), dtype=np.int64)
    for i, col in enumerate(walsh(2)):
        fi = np.outer(col, col)
        terms = [(s, u) for s in off[i]]+[(s, ip) for s in diag[i]]
        assert len(terms) <= len(mates)
        for j, (s, letter) in enumerate(terms):
            v += tensor(s, mates[j], fi, letter)
        target += 16*K*tensor(fi, rows[i]*(P*ip-jp)+cols[i]*ip)
    support = np.ones_like(shift)-eye(2*q)-abs(mid)
    equal(abs(v), tensor(support, np.ones((4*P*K, 4*P*K), dtype=np.int64)))
    equal(v@v.T, tensor(eye(h), target))
    return dict(order=len(v), offDiagonal=rows, diagonal=cols, q=q, K=K, P=P,
                activePerGroup=[len(a)+len(b) for a, b in zip(off, diag)],
                gramDefect=0, supportDefect=0, excludedShifts=[0, q])


if __name__ == "__main__":
    report = dict(inputs={f: sha256(Path(__file__).with_name(f).read_bytes()).hexdigest()
                          for f in ("overlay.py", "split.py")},
                  direct=[check([2, 1, 0, 1], [0, 1, 2, 1]),
                          check([4, 2, 0, 0], [0, 0, 2, 4])],
                  scope="The two central slots are zero. Tests the shared skew part only; "
                        "does not supply a compatible core or a Hadamard matrix.")
    Path(__file__).with_suffix(".json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf8")
    print(report)
