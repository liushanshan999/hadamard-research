"""Test the four-piece midpoint in actual coordinates and by tensor factors."""
from hashlib import sha256
from pathlib import Path
import json
import numpy as np

from split import W, R, I, J, X, Z, eye, equal, tensor, walsh, masks
from midpoint import phi


def factors(k):
    assert k >= 3
    K, m = 2**k, 2**(k-2)
    w, v = walsh(k-2), tensor(R, walsh(k-3))
    c = sum(masks(k-2))
    lower = tensor(I, c, W)
    upper = tensor(J, w, W)
    l = lower+upper
    n = tensor(Z, c, W)+tensor(J, v, R)
    a = tensor(Z, w, W)
    b = tensor(I, v, W)
    d = tensor(X, v, R)
    e = tensor(X, w, I)
    f = tensor(J, v, J)
    equal(w@v, -v@w)
    equal(c@v, -v@c)
    equal(abs(l), abs(n))
    equal(abs(l)+tensor(eye(2*m), np.ones_like(I)), np.ones_like(l))
    equal(abs(a), abs(b))
    equal(abs(d), abs(e)+abs(f))
    equal(abs(a)+abs(d), np.ones_like(a))
    equal(l.T, -l)
    equal(n.T, -n)
    for h in (l, n):
        equal(h@h.T, (K-2)*eye(K))
    for idx, h in enumerate((a, b, d, e, f)):
        equal(h.T, h)
        equal(h@h, K//(2 if idx < 3 else 4)*eye(K))
        if idx:
            equal(a@h, -h@a)
    for h in (a, b):
        for s in (lower, upper, tensor(eye(2*m), J)):
            equal(h@s, -s@h)
    for h in (a, d, f):
        equal(h@n, -n@h)
    equal(e@l, -l@e)
    defect = int(abs(l@f+f@l).max())
    assert defect > 0
    return (lower, upper, n, a, b, d, e, f), defect


def spectra(K, p):
    h = 3*K//2-1
    contrasts = [h+4*(1+(K-1)*p)+2*K*p, h+2*K, h+p-1+K*p, h+p-1+K*p]
    lines = [h+4, h+2*K, h+p*p-1, h+p*p-1]
    return contrasts, lines


def direct(p, k, factors_):
    K, t = 2**k, 4*p
    ip, jp = eye(p), np.ones((p, p), dtype=np.int64)
    sq = {x*x % p for x in range(1, p)}
    u = np.array([[0 if i == j else 1 if (i-j) % p in sq else -1
                   for j in range(p)] for i in range(p)], dtype=np.int64)
    equal(u@u, p*ip-jp)
    lower, upper, n, a, b, d, e, f = factors_
    f0, f1, f2, f3 = [np.outer(x, x) for x in walsh(2)]
    diag = tensor(2*eye(4)-f0, ip)
    block = tensor(f2, (jp-ip+u)//2)+tensor(f3, (jp-ip-u)//2)+diag
    diagonal_part = tensor(lower+upper, f2-f0)+tensor(n, f1+f3)
    assert (diagonal_part % 2 == 0).all()
    T = (tensor(eye(K), block)+tensor(eye(K//2), J, f0, ip-u)
         +tensor(diagonal_part//2, ip)+tensor(lower-upper, f0, u))
    M = (tensor(a, diag)+tensor(b, f0, u)+tensor(d, f1, ip)
         +tensor(e, f2, u)+tensor(f, f3, u))
    core = tensor(I, T)+tensor(J, M)
    assert (abs(core) == 1).all()
    equal(T@M.T, M@T.T)
    cv, av = spectra(K, p)
    assert all((x-y) % p == 0 for x, y in zip(av, cv))
    target = sum(tensor(fj, x*ip+((y-x)//p)*jp)
                 for fj, x, y in zip((f0, f1, f2, f3), cv, av))
    equal(core@core.T, tensor(eye(2*K), target))
    return dict(P=p, K=K, order=len(core), contrastOver4=cv, allOnesOver4=av,
                distinctEntries=np.unique(core).tolist(), crossDefect=0, gramDefect=0,
                isHadamard=bool(np.array_equal(target, len(core)*eye(t))))


def lift(K, p):
    cv, av = spectra(K, p)
    m = 7*K//2-1
    r = p-1-K
    assert cv[0]-m == 6*K*K+(6*K-4)*r and cv[1] == m
    assert cv[2]-m == cv[3]-m == K*K+(K+1)*r
    assert av[2]-m == av[3]-m == K*K+2*(K+1)*r+r*r
    assert (cv[0]-av[0], cv[1]-av[1], cv[2]-av[2]) == ((6*K-4)*p, 0, -p*r)
    if K % 32 == 0 and r % (32*K) == 0:
        assert all((x-m) % (32*K) == 0 for x in cv+av[2:])
        assert phi(cv+[0]*4) % (32*K) == 0


if __name__ == "__main__":
    report = dict(inputs={s:sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
                         for s in ("quarters.py", "midpoint.py", "split.py")},
                  factors=[], direct=[], integerCases=0)
    for k in range(3, 9):
        blocks, defect = factors(k)
        report["factors"].append(dict(K=2**k, oldDefect=defect, correctedDefect=0))
        for p in (5, 13, 17):
            if 8*p*2**k <= 1100:
                report["direct"].append(direct(p, k, blocks))
    for k in (5, 6, 7, 8, 12, 20, 40):
        for b in (0, 1, 3, 7, 187):
            lift(2**k, 1+(1+32*b)*2**k)
            report["integerCases"] += 1
    report["scope"] = ("Dense cores and outer factors are checked separately. "
                       "Integer cases test polynomial identities, not primality or completion.")
    Path(__file__).with_suffix(".json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf8")
    print(report)
