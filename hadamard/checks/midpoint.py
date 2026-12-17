"""Necessary congruences for a balanced binary core and equal midpoint pieces."""
from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement
from pathlib import Path
import json
import numpy as np

from pairs import small
from multimask import columns
from split import W, R, I, J, eye, equal, tensor, walsh, masks


def phi(v):
    return v[0]-v[1]+v[2]-v[3]+v[4]-v[5]-v[6]+v[7]+4*(v[2]-v[1])


def invariant():
    for p in (1, 5):
        for data in small:
            v = columns(p, data)
            assert phi(v) % 8 == 0 and (v[0]-v[1]) % 4 == (v[2]-v[3]) % 4 == 0
            assert (v[2]-v[1]) % 2 == 0 and all(x % 2 == 0 for x in v[4:8])


def direct(p, k):
    K, t = 2**k, 4*p
    ip, jp = eye(p), np.ones((p, p), dtype=np.int64)
    sq = {x*x % p for x in range(1, p)}
    u = np.array([[0 if i == j else 1 if (i-j) % p in sq else -1
                   for j in range(p)] for i in range(p)], dtype=np.int64)
    equal(u@u, p*ip-jp)
    f = [np.outer(x, x) for x in walsh(2)]
    h = 2*eye(4)-f[0]
    diag = tensor(h, ip)
    a = tensor(f[2], (jp-ip+u)//2)+tensor(f[3], (jp-ip-u)//2)+diag
    b = tensor(f[0], ip-u)
    cplus, cminus = diag-tensor(f[0], u), diag+tensor(f[0], u)
    ss = masks(k)
    T = tensor(eye(K), a)+tensor(ss[0], b)+tensor(ss[-1], cplus)
    for x in ss[1:-1]:
        T += tensor(x, cminus)
    Y = tensor(R, walsh(k-1))
    H = walsh(k)
    equal(Y@H, -H@Y)
    for z in ss:
        equal(z@Y, -Y@z)
    D = tensor(H, diag)+tensor(Y, f[1], u)
    equal(T@D.T, D@T.T)
    core = tensor(I, T)+tensor(J, D)
    assert (abs(core) == 1).all()
    d = 2*K-1
    cv = [d+4*(1+(K-1)*p), d+4*K*p, d+p-1, d+p-1]
    av = [d+4, d, d+p*p-1, d+p*p-1]
    target = sum(tensor(f[i], cv[i]*ip+((av[i]-cv[i])//p)*jp) for i in range(4))
    equal(core@core.T, tensor(eye(2*K), target))
    assert phi(cv+[0]*4) == -16*K*p
    return dict(P=p, K=K, order=2*K*t, contrastOver4=cv, allOnesOver4=av,
                residue=phi(cv+[0]*4) % (32*K))


def atom(a):
    v = columns(1, a)
    return v+((a[3][2]**2-a[3][3]**2)//4,)


def screen(d):
    # P == 1 mod 128. q = d*(P-1)/K is forced integral by contrasts 2 and 1.
    bank = sorted(set(atom(a) for a in small))
    counts = Counter()
    witnesses = []
    for indices in combinations_with_replacement(range(len(bank)), d):
        v = tuple(map(sum, zip(*(bank[i] for i in indices))))
        counts["total"] += 1
        if (4*d+phi(v)) % (32*d):
            continue
        counts["phi"] += 1
        if any(x % (8*d) for x in v[4:8]) or (v[2]-v[3]) % (16*d):
            continue
        counts["contrast"] += 1
        if v[12] % (4*d):
            continue
        counts["leading"] += 1
        q = (v[1]-v[2]) % (8*d)
        if (4*(d-q)+v[0]-v[1]) % (16*d):
            continue
        if (v[10]-q) % (4*d) or (v[11]-q) % (4*d):
            continue
        counts["width"] += 1
        if len(witnesses) < 3:
            witnesses.append(dict(qMod8d=q, values=[bank[i] for i in indices]))
    return dict(pieces=d, types=len(bank), counts={s:counts[s] for s in
                ("total", "phi", "contrast", "leading", "width")}, samples=witnesses)


if __name__ == "__main__":
    invariant()
    results = [screen(d) for d in (1, 2, 4)]
    print(results, flush=True)
    report = dict(inputs={s:sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
                          for s in ("midpoint.py", "split.py", "multimask.py", "pairs.py")},
                  masks=len(small), primeClassesMod8=[1, 5],
                  direct=[direct(p, k) for p, k in ((5, 2), (5, 3), (5, 4), (13, 2))],
                  screening=results,
                  scope="Necessary conditions for P=1 mod 128 and K a power of two >=128. "
                        "Leading filter assumes equal ordinary masses. Not a construction.")
    Path(__file__).with_suffix(".json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf8")
    print(len(report["direct"]), "dense two-layer identities passed")
