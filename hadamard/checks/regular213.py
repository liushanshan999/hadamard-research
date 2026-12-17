"""A compact sign generator and exact all-shift check on F_3^2 x F_71^2."""
from hashlib import sha256
from pathlib import Path
from itertools import product
import json
import numpy as np


P = 71
N = 9*P*P
BASE = (3, 3, P, P)

# Each string lists one row of four coordinates. The missing four classes are zero.
EVEN = {
    0: "--+0 -+-0 ++0+ +--0 +-0+ +0-- 0--+ 0--- +0+-",
    1: "++0+ -+0- ++-0 -+0+ -+-0 0-++ -0+- -0++ 0--+",
    4: "0--- 0-++ -0+- 0++- +0+- -+0+ +++0 ++-0 -+0-",
    5: "+0++ +0-+ 0--- -0++ 0+++ +++0 -+0- +-0+ +-+0",
}
SEEDS = "000+ 00+0 ++++ +--+ -000 0-00 --++ -+-+"
PERMS = [
    [1, 2, 3, 4], [1, 2, 3, 4], [2, -1, 4, -3],
    [1, 2, 3, 4], [-2, 1, -4, 3], [3, -4, -1, 2],
    [-4, -3, 2, 1], [4, 3, -2, -1], [-3, 4, 1, -2],
]


def decode(words):
    return np.array([[{"+": 1, "-": -1, "0": 0}[s] for s in w] for w in words.split()],
                    dtype=np.int64)


def data():
    a = np.zeros((8, 9, 4), dtype=np.int64)
    for i, rows in EVEN.items():
        a[i] = decode(rows)
    perms = np.array(PERMS)
    b = decode(SEEDS)[:, abs(perms)-1]*np.sign(perms)
    assert (abs(a)+abs(b) == 1).all()
    assert (abs(a.sum(axis=0)) == 1).all()
    return a, b


def functions():
    a, b = data()
    f = np.zeros((9, P, P, 4), dtype=np.int8)
    f[:, 0, 0] = a.sum(axis=0)
    x, y = 1, 0
    for i in range(P+1):
        for t in range(1, P):
            h, j = divmod(i, 8)
            chi = pow(t, (P-1)//2, P)
            r, s = t*x % P, t*y % P
            assert not f[:, r, s].any() and chi in (1, P-1)
            f[:, r, s] = (-1)**h*(a[j]+(1 if chi == 1 else -1)*b[j])
        x, y = (x-4*y) % P, (4*x+y) % P
    assert y == 0 and (abs(f) == 1).all()
    return f.reshape(*BASE, 4)


def bit_check(f):
    # Bit i represents one sign. Rotate digit blocks separately to avoid carries.
    base = f.shape[:-1]
    size = int(np.prod(base))
    words = [int.from_bytes(np.packbits(v < 0, bitorder="little"), "little")
             for v in f.reshape(-1, 4).T]
    full = (1 << size)-1
    strides = [int(np.prod(base[i+1:])) for i in range(len(base))]
    count = 0
    largest = 0

    def visit(u, depth, ident):
        nonlocal count, largest
        if depth == len(base):
            corr = 4*size-2*sum((a ^ b).bit_count() for a, b in zip(words, u))
            if ident:
                assert corr == 4*size
            else:
                largest = max(largest, abs(corr))
            count += 1
            return
        t, n = strides[depth], base[depth]
        low = full//((1 << (n*t))-1)*((1 << t)-1)
        high = full ^ low
        for j in range(n):
            visit(u, depth+1, ident and j == 0)
            u = [((a << t) & high) | ((a >> ((n-1)*t)) & low) for a in u]

    visit(words, 0, True)
    assert count == size and largest == 0
    return count, largest


def reduced():
    a, b = data()
    x, y = 1, 0
    pairs = []
    for _ in range(P+1):
        pairs.append((x, y))
        x, y = (x-4*y) % P, (4*x+y) % P
    x, y = np.array(pairs).T
    det = (x[:, None]*y-y[:, None]*x) % P
    chi = -np.ones(P, dtype=np.int64)
    chi[np.arange(1, P)**2 % P] = 1
    chi[0] = 0
    k = chi[det]
    assert np.array_equal(k.T@k, P*np.eye(P+1, dtype=np.int64))
    ids = np.arange(P+1)
    h, j = ids//8, ids % 8
    aa = ((-1)**h)[:, None, None]*a[j]
    bb = ((-1)**h)[:, None, None]*b[j]
    g = (k@bb.reshape(P+1, -1)).reshape(bb.shape)
    f0 = aa.sum(axis=0)
    assert (abs(f0) == 1).all()
    assert (abs(f0.sum(axis=0)) == 3).all()
    for u, v in product(range(3), repeat=2):
        z = np.arange(9)
        s = ((z//3+u) % 3)*3+(z+v) % 3
        goal = 36 if not u and not v else 0
        assert int((f0*f0[s]).sum()) == goal
        real = (P*aa*aa[:, s]+g*g[:, s]).sum(axis=(1, 2))
        imag = (aa*g[:, s]-g*aa[:, s]).sum(axis=(1, 2))
        assert (real == P*goal).all() and not imag.any()
    return dict(lines=len(pairs), shiftsPerLine=9, gramDefect=0, crossDefect=0)


def square(f):
    # CRT: row i and column j of each square are (i,j) reduced in both fields.
    i, j = np.indices((213, 213))
    return f[i % 3, j % 3, i % P, j % P]


# Signed function number, coefficient of the row index, coefficient of the column index.
BLOCKS = (
    ((-1,-1,1), (2,-1,-1), (3,-1,-1), (4,-1,-1)),
    ((2,-1,-1), (1,-1,1), (-4,1,1), (3,1,1)),
    ((3,-1,-1), (4,1,1), (1,-1,1), (-2,1,1)),
    ((4,-1,-1), (-3,1,1), (2,1,1), (1,-1,1)),
)


def line(f, index, *, column=False):
    """One row (or column) of H in CRT order. f = square(functions())."""
    m = len(f)
    assert f.shape == (m, m, 4)
    if not 0 <= index < 4*m*m:
        raise IndexError(index)
    block, pos = divmod(index, m*m)
    i, j = divmod(pos, m)
    x, y = np.indices((m, m))
    out = []
    for other in range(4):
        v, a, b = BLOCKS[other][block] if column else BLOCKS[block][other]
        if column:
            a, b = b, a
        out.append(np.sign(v)*f[(a*i+b*x) % m, (a*j+b*y) % m, abs(v)-1])
    return np.stack(out).ravel().astype(np.int32)


def array_check(f):
    # Check all off-diagonal block products symbolically, as signed correlations
    # sum_y F_i(a*x+b*y) F_j(c*z+d*y) with a,b,c,d in {1,-1}.
    from collections import Counter
    for r in range(4):
        for s in range(r+1, 4):
            terms = Counter()
            for (i,a,b),(j,c,d) in zip(BLOCKS[r],BLOCKS[s]):
                # Change summation variable to a*x+b*y; the second input then is
                # b*d*t - a*b*d*x + c*z. Swapping the functions is also allowed.
                u, v, w = b*d, -a*b*d, c
                key = min((abs(i), abs(j), u, v, w),
                          (abs(j), abs(i), u, -u*v, -u*w))
                terms[key] += 1 if i*j > 0 else -1
            assert not any(terms.values())
    for row in BLOCKS:
        assert sorted(abs(i) for i,a,b in row) == [1, 2, 3, 4]
        assert all(abs(a) == abs(b) == 1 for i,a,b in row)
    signs = np.sign(np.array(BLOCKS)[:, :, 0])
    assert (signs.sum(axis=0) == 2).all() and (signs.sum(axis=1) == 2).all()
    m = len(f)
    ids = [i*m*m+j for i in range(4) for j in (0, 1, m, 7283, m*m-1)]
    r = np.stack([line(f, i) for i in ids])
    c = np.stack([line(f, j, column=True) for j in ids])
    assert np.array_equal(r[:, ids], c[:, ids].T)
    for a in (r, c):
        assert (abs(a) == 1).all() and (a.sum(axis=1) == 2*m).all()
        assert np.array_equal(a@a.T, 4*m*m*np.eye(len(ids), dtype=np.int64))
    return dict(symbolicOffDiagonalPairs=6, sampledRows=len(ids), sampledColumns=len(ids))


if __name__ == "__main__":
    f = functions()
    sums = f.reshape(-1, 4).sum(axis=0)
    assert (sums == 213).all()
    check = reduced()
    count, largest = bit_check(f)
    crt = square(f)
    array = array_check(crt)
    words = np.where(crt.reshape(N,4).T == 1, b"+", b"-")
    plain = b"".join(v.tobytes()+b"\n" for v in words)
    assert len(plain) == 4*(N+1)
    Path(__file__).with_suffix(".txt").write_bytes(plain)
    report = dict(order=4*N, parameter=213, commonSum=426, group=list(BASE),
                  componentSums=sums.tolist(), shifts=count, largestNonzeroCorrelation=largest,
                  reduced=check, array=array, sourceSHA256=sha256(Path(__file__).read_bytes()).hexdigest(),
                  signsSHA256=sha256(plain).hexdigest(),
                  scope="All group shifts, all symbolic block cancellations, sample rows and columns; "
                        "no dense H or dense H H^T formed.")
    Path(__file__).with_suffix(".json").write_text(json.dumps(report,indent=2)+"\n", encoding="utf8")
    print(report)
