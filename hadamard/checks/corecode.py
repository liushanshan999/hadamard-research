"""Check the fixed-side mod-p direction criterion on the order-28 example."""
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

import numpy as np

from border12 import complete, gs


P, Q, CORE, WIDTH = 3, 4, 16, 12


def equal(a, b):
    if not np.array_equal(a, b):
        raise ArithmeticError("Failed exact integer identity")


def enumerate_directions(a, d):
    zmat = a.T @ d // 2
    if not np.array_equal(a.T @ d, 2 * zmat):
        raise ArithmeticError("A^T D is not even")
    row = zmat[0]
    out = []
    for tail in product((-1, 1), repeat=WIDTH - 1):
        k = np.asarray((1, *tail), dtype=np.int64)
        if row @ k % 4 != 2 or np.any(zmat @ k % P):
            continue
        numerator = -(zmat @ k)
        if np.any(numerator % (2 * P)):
            raise ArithmeticError("A modular codeword did not lift integrally")
        e = numerator // (2 * P)
        if np.all(np.abs(e) == 1):
            out.append((e, k))
    return zmat, out


def check_transform(a, d, e, k, transform):
    dt = d @ transform
    et = e
    kt = k @ transform
    zmat, directions = enumerate_directions(a, dt)
    equal(zmat.T @ zmat, 4 * P * Q * np.eye(WIDTH, dtype=np.int64))
    equal(zmat @ zmat.T,
          4 * P * (Q * np.eye(CORE, dtype=np.int64)
                   - np.kron(np.eye(4, dtype=np.int64),
                             np.ones((Q, Q), dtype=np.int64))))
    if not np.all(zmat % 2):
        raise ArithmeticError("Z is not odd")
    if not np.all(zmat.sum(axis=1) % 4 == zmat[0].sum() % 4):
        raise ArithmeticError("Z row sums do not agree modulo four")

    signs = np.asarray([krow for _, krow in directions], dtype=np.int64)
    equal(signs @ signs.T, 4 * P * np.eye(WIDTH, dtype=np.int64))
    if len(directions) != WIDTH:
        raise ArithmeticError("Unexpected number of sign directions")

    expected = [(et[:, j], kt[j]) for j in range(WIDTH)]
    for ee, kk in expected:
        if not any(np.array_equal(kk, s * krow)
                   and np.array_equal(ee, s * erow)
                   for erow, krow in directions for s in (-1, 1)):
            raise ArithmeticError("A corner-block row was not recovered")
    return len(directions)


def run():
    words = ("-+++", "+-++", "++-+", "++++")
    a = gs(words)
    h = complete(a)
    d = h[:CORE, CORE:]
    e = h[CORE:, :CORE].T
    k = h[CORE:, CORE:]
    equal(a @ a.T,
          4 * P * np.eye(CORE, dtype=np.int64)
          + 4 * np.kron(np.eye(4, dtype=np.int64),
                        np.ones((Q, Q), dtype=np.int64)))
    equal(d.T @ d, 4 * Q * np.eye(WIDTH, dtype=np.int64))
    equal(e.T @ e, 4 * Q * np.eye(WIDTH, dtype=np.int64))
    equal(k @ k.T, 4 * P * np.eye(WIDTH, dtype=np.int64))

    identity = np.eye(WIDTH, dtype=np.int64)
    swap = identity[:, list(range(1, WIDTH)) + [0]]
    signed = identity.copy()
    signed[:, ::2] *= -1
    cases = [
        (identity, "given"),
        (swap, "column_cycle"),
        (signed, "alternating_column_signs"),
    ]
    checked = []
    for transform, name in cases:
        checked.append(dict(name=name,
                            recovered=check_transform(a, d, e, k, transform)))
    return dict(order=28, prime=P, q=Q, directions=checked,
                source_sha256={
                    name: sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                    for name in ("border12.py", "corecode.py")})


if __name__ == "__main__":
    result = run()
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(result, indent=2) + "\n", encoding="utf8")
    print(result)
