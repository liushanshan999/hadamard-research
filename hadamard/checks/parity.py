"""Integer checks for the group-2 obstruction; no floating rank tests."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import numpy as np

from quarters import factors
from split import I, W, X, J, Z, R, equal, eye, walsh, tensor, masks


def tiles():
    signs = [np.array(x, dtype=np.int64).reshape(2, 2)
             for x in product((-1, 1), repeat=4)]
    diag = []
    off = []
    for u, v in product(signs, repeat=2):
        h, t = (u+v)//2, (u-v)//2
        if np.array_equal(h@W, W@h) and np.array_equal(t@W, -W@t):
            p, r = h[0, 1], t[0, 0]
            b, d = h[0, 0]-p, t[0, 1]+r
            equal(h, b*I+p*W)
            equal(t, d*J+r*R)
            assert b*b+p*p+r*r == 1
            diag.append((b, p, r))
        if (np.array_equal(v, u.T) and np.array_equal(h@W, -W@h)
                and np.array_equal(t@W, W@t)):
            equal(t, 0*I)
            equal(h, u[0, 0]*R)
            off.append(h)
    assert diag and len(off) == 2
    return dict(pairs=len(signs)**2, diagonalAdmissible=len(diag),
                crossDiagonalAdmissible=len(off))


def inspect(k):
    K, m = 2**k, 2**(k-2)
    (lower, upper, _, a, _, _, e, _), _ = factors(k)
    w, c = walsh(k-2), sum(masks(k-2))
    equal(abs(c), np.ones_like(c)-eye(m))
    equal(c.T, -c)
    equal(w.T, w)
    equal(a@e, m*tensor(J, eye(m), W))
    equal((lower+upper)@a@e, -2*m*tensor(tensor(I, w)-tensor(J, c), I))
    # Check the Z coefficient before using symmetry or commutation with w.
    t = np.arange(m*m, dtype=np.int64).reshape(m, m)
    s = (t+t.T) % 7-2
    r = (t*t.T) % 5-1
    h = tensor(X, s, R)+tensor(Z, r, R)+tensor(I, t, W)+tensor(J, t, I)
    delta = tensor(tensor(I, w)-tensor(J, c), I)
    y = delta@h+h@delta
    equal(y[:2*m, :2*m]-y[2*m:, 2*m:], 2*tensor(w@r+r@w-c@s+s@c, R))
    return K


def attachment(k):
    # One skew letter on group 2. Its Gram is constant but the midpoint error survives.
    K, q = 2**k, 3
    (lower, upper, _, a, _, _, e, _), _ = factors(k)
    H, L = walsh(k), lower+upper
    D = tensor(X, walsh(k-2), W)
    T, M = 5*eye(K)+L, a
    equal(H@L, -L@H)
    equal(T@H.T, H@T.T)
    equal(a@H+H@a, K*tensor(eye(K//2), I))
    assert (e@H+H@e).any()
    z = np.roll(eye(2*q), 1, axis=0)
    z[0, -1] = -1
    mid = z@z@z
    U, V = z-z.T, mid@(z+z.T)
    G = tensor(R, walsh(k-1))
    equal(H, a+D)
    equal(G, a-D)
    equal(a@D+D@a, 0*a)
    equal(e@D+D@e, (K//2)*tensor(eye(K//2), W))
    equal(G@L, -L@G)
    equal(H@G, -G@H)
    core = tensor(eye(2*q), T)+tensor(mid, M)
    outer = 2*(tensor(U, H)+tensor(V, G))
    gram = outer@outer.T
    equal(gram, 16*K*eye(2*q*K))
    defect = (core+outer)@(core+outer).T-core@core.T-gram
    correction = 2*(tensor(mid@U, M@H.T+H@M.T)+tensor(mid@V, M@G.T+G@M.T))
    equal(defect, -correction)
    equal(M@G+G@M, K*eye(K))
    assert int(abs(defect).max()) == 2*K
    # Evaluate z at i using its integer real and imaginary parts. For q=3,
    # the skew part reduces to -i(a-4H), including the midpoint.
    x = np.arange(2*q)
    real = tensor(np.array([[1], [0], [-1], [0]])[x % 4], eye(K))
    imag = tensor(np.array([[0], [-1], [0], [1]])[x % 4], eye(K))
    equal(tensor(z, eye(K))@real, -imag)
    equal(tensor(z, eye(K))@imag, real)
    compressed = (M-4*H)@(M-4*H).T-M@M.T-16*K*eye(K)
    equal(compressed, -4*K*eye(K))
    for basis in (real, imag):
        equal(defect@basis, basis@compressed)
    # Difference between the two Paley contrasts divided by 2 sqrt(P).
    fixed = tensor(mid, a)+outer
    slope = tensor(mid, 2*e)
    mixed = fixed@slope.T+slope@fixed.T
    equal(mixed, K*tensor(2*(U-V)@mid.T, eye(K//2), W))
    assert mixed.any()
    return dict(K=K, scaledOrder=2*q*K, externalGramDefect=0,
                identityCrossDefect=0, midpointCrossDefect=int(abs(defect).max()),
                atImaginaryUnitScalar=int(compressed[0, 0]),
                contrastMixedMax=int(abs(mixed).max()))


if __name__ == "__main__":
    out = dict(inputs={f: sha256(Path(__file__).with_name(f).read_bytes()).hexdigest()
                       for f in ("parity.py", "quarters.py", "split.py")},
               tiles=tiles(), tensorOrders=[inspect(k) for k in range(3, 9)],
               groupTwoAllOnes=[attachment(k) for k in range(3, 6)],
               scope="Local signs and tensor products. The general impossibility "
                     "argument is in notes/parity.md, not inferred from a numerical search.")
    Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2)+"\n", encoding="utf8")
    print(out)
