"""Exact finite checks for notes/alternate-algebra.md."""
from itertools import product
from collections import Counter
import numpy as np


def check():
    v = np.array([[1, 1, 1, 1], [1, 1, -1, -1]], dtype=np.int64)
    family = np.array(list(product((-1, 1), repeat=16)), dtype=np.int64).reshape(-1, 4, 4)
    transposed = family.transpose(0, 2, 1)
    balanced = np.all((family + transposed) @ v.T == 0, axis=(1, 2))
    skew = (family - transposed)[balanced] // 2
    assert not skew[:, :2, :2].any() and not skew[:, 2:, 2:].any()
    norms = ((skew @ v.T) ** 2).sum(axis=1)
    assert np.array_equal(norms[:, 0], norms[:, 1])
    print("A:", len(family), "balanced:", len(skew),
          "squared norms of D f0:", dict(Counter(norms[:, 0].tolist())))
    F = [np.outer(x, x) for x in v]
    H = np.ones((4, 4), dtype=np.int64) - 2 * np.eye(4, dtype=np.int64)
    for p in (3, 7, 11, 19, 23, 31, 43):
        squares = {a*a % p for a in range(1, p)}
        U = np.array([[0 if a == b else (1 if (a-b) % p in squares else -1)
                       for b in range(p)] for a in range(p)], dtype=np.int64)
        I = np.eye(p, dtype=np.int64)
        assert np.array_equal(U.T, -U) and np.array_equal(U @ U.T, p*I - 1)
        L = [np.kron(f, U) + np.kron(H, I) for f in F]
        for a, f in zip(L, F):
            assert (abs(a) == 1).all()
            rhs = 4*np.eye(4*p, dtype=np.int64) + 4*np.kron(f, p*I - 1)
            assert np.array_equal(a @ a.T, rhs)
        comm = L[0] @ L[1].T - L[1] @ L[0].T
        assert comm.any() and np.array_equal(comm, 2*np.kron((F[0]-F[1]) @ H, U))
        print("P:", p, "passed")


if __name__ == "__main__":
    check()
