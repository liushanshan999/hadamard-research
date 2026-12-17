"""Two paired sign systems on F_71^2, lifted along the six lines of F_5^2."""
from hashlib import sha256
from pathlib import Path
import json
import numpy as np
from regular213 import array_check, bit_check, decode


F_ODD = decode("0+0+ 0+0- +0+- 0+++ +0-0 -0-0 -+0- ++-0")
G_ODD = decode("0+0+ 0+0- 0--- +0+- +0-0 -0-0 --+0 -+0-")
F_EVEN = decode("+0+0 +0-0 0+00 -000 0+0+ 0-0- 00+0 000+")
G_EVEN = decode("-0-0 -0+0 +000 0+00 0-0- 0+0+ 000+ 00-0")
C = np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]], dtype=np.int64)


def plane(p, z, eta, h):
    # Directions given by powers of 1 + z*i, with i^2 = eta.
    v = []
    x, y = 1, 0
    for _ in range(p+1):
        v.append((x,y))
        x,y = (x+eta*z*y) % p, (y+z*x) % p
    v = np.array(v, dtype=np.int64)
    chi = -np.ones(p, dtype=np.int64)
    chi[np.arange(p)**2 % p] = 1
    chi[0] = 0
    k = chi[(v[:,0,None]*v[:,1]-v[:,1,None]*v[:,0]) % p]
    assert np.array_equal(k.T@k, p*np.eye(p+1, dtype=np.int64))
    j = np.arange(p+1)
    repeat = (-1)**(j//h)[:,None]*np.eye(h, dtype=np.int64)[j % h]
    folded = k[:h]@repeat
    assert np.array_equal(k@repeat, repeat@folded)
    return v, chi, repeat, folded


def grid(info, a, b):
    v, chi, repeat, _ = info
    p = len(chi)
    f = np.zeros((p, p, *a.shape[1:]), dtype=np.int8)
    f[0,0] = a.sum(axis=0)
    x = np.einsum("ij,j...->i...", repeat, a)
    y = np.einsum("ij,j...->i...", repeat, b)
    for t in range(1,p):
        i,j = t*v.T % p
        f[i,j] = x+chi[t]*y
    assert (abs(f) == 1).all()
    return f


def construct():
    base = plane(71,4,-1,8)
    lift = plane(5,2,2,2)
    assert lift[-1].tolist() == [[-2,-1],[-1,2]]
    assert np.array_equal(C.T, -C) and np.array_equal(C.T@C, np.eye(4, dtype=int))
    x,y = base[-1]@F_ODD, base[-1]@G_ODD
    for a,b in [(F_EVEN,x), (G_EVEN,y)]:
        assert ((71*a*a+b*b).sum(axis=1) == 4*71).all()
        assert (abs(a.sum(axis=0)) == 1).all()
    mixed = []
    for op in [np.eye(4, dtype=int), C]:
        v = (71*(F_EVEN*(G_EVEN@op.T))+x*(y@op.T)).sum(axis=1)
        mixed.append(v)
        assert F_EVEN.sum(axis=0)@(G_EVEN.sum(axis=0)@op.T) == 0
    assert not (2*mixed[0]+mixed[1]).any()
    f = grid(base,F_EVEN,F_ODD).astype(np.int64)
    g = grid(base,G_EVEN,G_ODD).astype(np.int64)
    assert np.array_equal(f[...,0]*f[...,1], -g[...,0]*g[...,1])
    assert np.array_equal(f[...,2]*f[...,3], -g[...,2]*g[...,3])
    u,v = (f-f@C.T)//2, (g-g@C.T)//2
    assert (abs(u)+abs(v) == 1).all()
    out = grid(lift, np.stack((u,u@C.T)), np.stack((v,v@C.T)))
    return out, dict(baseK=base[-1].tolist(), liftK=lift[-1].tolist(),
                     mixed=np.stack(mixed).tolist())


def square(f):
    i,j = np.indices((355,355))
    return f[i % 5, j % 5, i % 71, j % 71]


if __name__ == "__main__":
    f, reduced = construct()
    sums = f.reshape(-1,4).sum(axis=0)
    assert (sums == 355).all()
    count, largest = bit_check(f)
    crt = square(f)
    array = array_check(crt)
    words = np.where(crt.reshape(-1,4).T == 1, b"+", b"-")
    data = b"".join(row.tobytes()+b"\n" for row in words)
    assert len(data) == 4*(355**2+1)
    source = Path(__file__)
    source.with_suffix(".txt").write_bytes(data)
    report = dict(order=4*355**2, parameter=355, commonSum=710, group=list(f.shape[:-1]),
                  componentSums=sums.tolist(), shifts=count, largestNonzeroCorrelation=largest,
                  reduced=reduced, array=array, signsSHA256=sha256(data).hexdigest(),
                  sourceSHA256=sha256(source.read_bytes()).hexdigest(),
                  sharedSHA256=sha256(source.with_name("regular213.py").read_bytes()).hexdigest())
    source.with_suffix(".json").write_text(json.dumps(report,indent=2)+"\n", encoding="utf8")
    print(report)
