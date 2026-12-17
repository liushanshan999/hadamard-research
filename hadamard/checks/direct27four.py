"""Exact Boolean-moment enumeration for a one-sided tensor frame at the fixed core."""
from pathlib import Path
from itertools import product
from hashlib import sha256

import numpy as np


# These lists use bit masks for the subsets of {0,1,2,3}.
LINEAR = [1, 2, 4, 8]
QUADRATIC = [3, 5, 6, 9, 10, 12]
HIGH = [7, 11, 13, 14, 15]
SHIFTS = np.arange(16)[:, None] ^ np.arange(16)
SOLUTION_MASKS = [0, 0x480120, 0x1209048, 0x1B1F8D8, 0x4800012]


def anf(values):
    a = values.copy()
    for i in LINEAR:
        cols = [x for x in range(16) if x & i]
        a[..., cols] ^= a[..., [x ^ i for x in cols]]
    return a


def kernel_polynomials():
    lines = Path(__file__).with_name('direct27cert.txt').read_text().splitlines()
    digest = sha256(('\n'.join(lines) + '\n').encode('ascii')).hexdigest()
    assert digest == 'b268684049d3eb25dd62abaf851deb543610fb422da6718c5b6cc156243d7e9c'
    f = np.asarray([[1 if x == '+' else -1 for x in line] for line in lines],
                   dtype=np.int16)
    assert f.shape == (4, 432)
    y = np.arange(432)[:, None] // 16
    x = np.arange(432)[:, None] % 16

    def block(i, s, t):
        return f[i][((s*y+t*y.T) % 27)*16+(x ^ x.T)]

    a = block(0, -1, 1)
    b, c, d = [block(i, -1, -1) for i in range(1, 4)]
    bp, cp, dp = [block(i, 1, 1) for i in range(1, 4)]
    A = np.block([[-a,b,c,d],[b,a,-dp,cp],[c,dp,a,-bp],[d,-cp,bp,a]])
    h = np.array([[(-1)**((i&j).bit_count()) for j in range(4)] for i in range(4)],
                 dtype=np.int16)

    def transform(h):
        full = np.einsum('ia,ixjy,jb->abxy', h, A.T.reshape(4,432,4,432), h,
                         optimize=True)
        assert not (full % 4).any()
        return full // 4

    def checked_parity(f):
        for axis in (2, 3):
            sums = f.sum(axis=axis)
            assert np.all(sums == sums[..., :1])
            assert (sums & 1).all()
        return (f & 1).astype(np.uint8)

    F = transform(h)
    M = checked_parity(F)
    h[0] *= -1
    Ft = transform(h)
    assert np.all(checked_parity(Ft) ^ M)
    n = M[0,0]
    r = M[1,0] ^ n
    s = M[2,0] ^ n
    for i, j in product(range(4), repeat=2):
        assert np.array_equal(M[i,j], n ^ (((i^j)&1)*r) ^ (((i^j)>>1)*s))
    assert np.array_equal(r,r.T) and np.array_equal(s,s.T)

    def polynomials(n):
        kernels = np.stack([n,r,s]).reshape(3,27,16,27,16)
        origin = kernels[:,:,0,:]
        assert all(np.array_equal(kernels[:,:,x], origin[:,:,:,x^np.arange(16)])
                   for x in range(16))
        polys = anf(kernels[:,:,0,:])
        for i in HIGH:
            assert np.array_equal(polys[0,:,:,i], np.eye(27))
            assert not polys[1:,:,:,i].any()
        return polys

    return polynomials(n), polynomials(n.T)

def table(A):
    ans = np.zeros((len(A), 1), dtype=np.uint32)
    columns = (A.transpose(0,2,1) @ (1 << np.arange(27))).astype(np.uint32)
    for y in range(A.shape[-1]):
        ans = np.concatenate([ans, ans ^ columns[:,None,y]], axis=1)
    return ans


def search(polys):
    forms = polys[1:,:,:,QUADRATIC]
    qset = np.unique(forms.reshape(-1,6), axis=0)
    assert len(qset) == 4
    q, r = qset[1:3]
    assert sum(q*r[::-1]) % 2
    codes = {tuple(a*q^b*r):(a,b) for a,b in product(range(2), repeat=2)}
    kernels = np.array([codes[tuple(v)] for v in forms.reshape(-1,6)], dtype=np.uint32)
    kernels = kernels.reshape(2,27,27,2).transpose(0,3,1,2).reshape(4,27,27)
    low, high = table(kernels[:,:,:13]), table(kernels[:,:,13:])
    solutions = []
    for t in range(0, 1<<14, 64):
        a,b,c,d = low[:,None,:] ^ high[:,t:t+64,None]
        result = (a & d) ^ (b & c)
        inputs = np.arange(t<<13, (t+64)<<13, dtype=np.uint32).reshape(64,-1)
        loc = np.where(result == inputs)
        solutions.extend(map(int,result[loc]))
    assert set(solutions) == set(SOLUTION_MASKS)
    print('quartic solutions:', [hex(g) for g in SOLUTION_MASKS])
    return SOLUTION_MASKS


def kernel(a):
    a = a.copy()
    pivots = []
    for j in range(a.shape[1]):
        i = len(pivots)
        rows, = np.where(a[i:,j])
        if rows.size == 0:
            continue
        r = rows[0] + i
        a[[r,i]] = a[[i,r]]
        a[i,j] = 0
        a[a[:,j]==1] ^= a[i]
        a[i,j] = 1
        pivots.append(j)
    free = sorted(set(range(a.shape[1])) - set(pivots))
    out = np.zeros((len(free),a.shape[1]), dtype=a.dtype)
    out[:,pivots] = a[:len(pivots),free].T
    out[:,free] = np.eye(len(free), dtype=a.dtype)
    return out


def evaluate(polys, vectors):
    return np.einsum('rzyxu,nyu->rnzx', anf(polys)[...,SHIFTS], vectors,
                     optimize=True) & 1


def unpack(masks):
    return (np.asarray(masks, dtype=np.uint32)[...,None] >> np.arange(27) & 1).astype(np.uint8)


def cubic(polys, g):
    m = np.zeros((109,27,16), dtype=np.uint8)
    m[:,:,0] = unpack(g)
    for i in range(108):
        m[i+1,i//4,[0,LINEAR[i%4]]] ^= 1
    n, r, s = evaluate(polys, m)
    eq = anf((r&s)^n)[...,HIGH].reshape(109,-1)
    assert not eq[0].any()
    mat = eq[1:].T
    basis = kernel(mat)
    assert not (mat @ basis.T & 1).any()
    return basis


def quadratic(polys, g, basis, gs):
    m = np.zeros((1<<len(basis),27,16), dtype=np.uint8)
    m[:,:,0] = unpack(g)
    combos = (np.arange(len(m))[:,None] >> np.arange(len(basis))) & 1
    m[:,:,LINEAR] = (combos @ basis & 1).reshape(-1,27,4)
    m[:,:,0] ^= m[:,:,1:].sum(-1).astype(np.uint8) & 1
    n, r, s = evaluate(polys, m)
    rhs = anf((r&s)^n)
    assert not rhs[...,HIGH].any()
    rhs = rhs[...,QUADRATIC].reshape(len(m),-1)

    directions = np.zeros((162,27,16), dtype=np.uint8)
    for j in range(162):
        directions[j,j//6] = [(x&QUADRATIC[j%6])==x for x in range(16)]
    delta = anf(evaluate(polys, directions))
    assert not delta[...,HIGH].any()
    assert not delta[1:,:,:,LINEAR].any()
    a, b, c = delta[...,QUADRATIC]
    assert not b.any() and not c.any()
    assert np.array_equal(a[...,::-1].reshape(162,162), np.eye(162))
    dr, ds = delta[1:,:,:,0]
    z = np.einsum('tyzq,kz->tkyq', polys[1:,:,:,QUADRATIC], unpack(gs[1:]),
                  optimize=True).reshape(-1,27,6) & 1
    qr, qs = anf(np.stack([r[:1],s[:1]]))[...,QUADRATIC].reshape(2,27,6)
    mat = np.concatenate([a ^ (dr[...,None]*qs) ^ (ds[...,None]*qr),
                          z, qr[None], qs[None]]).reshape(-1,162)
    left = kernel(mat)
    assert not (mat @ left.T & 1).any()
    count = int(np.count_nonzero(~(rhs @ left.T % 2).any(axis=1)))
    return len(left), count


if __name__ == '__main__':
    assert __debug__
    orientations = kernel_polynomials()
    gs = search(orientations[0])
    expected = [(0,0,1), (4,5,0), (8,7,0), (8,5,0), (4,5,0)]
    for side, polys in zip('DE', orientations):
        for g, row in zip(gs,expected):
            basis = cubic(polys, g)
            defect, count = quadratic(polys, g, basis, gs)
            record = (len(basis), defect, count)
            print(f'{side} {g:#09x}: cubic dimension {len(basis)}, quadratic defect {defect}, '
                  f'surviving first-moment choices {count}')
            assert record == row
