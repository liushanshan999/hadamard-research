"""Quotient tables on F2^5 for the width-124 core at order 3452."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json
import numpy as np


edges = list(combinations(range(5), 2))
walsh = np.array([[(-1)**((i & j).bit_count()) for i in range(32)] for j in range(32)],
                 dtype=np.int64)
linear = (1-walsh)//2
affine = np.vstack((linear, 1-linear))
terms = np.array([linear[1 << i]*linear[1 << j] for i, j in edges])
forms = (np.array([[(i >> j) & 1 for j in range(10)] for i in range(1024)])@terms) % 2


def pfaffians():
    # Weight/2 modulo two on the 16-point hyperplane t.h=1, for h in a basis.
    raw = forms@linear[[1, 2, 4, 8, 16]].T
    assert (raw % 2 == 0).all()
    return ((raw//2) % 2)@(1 << np.arange(5))


def maps():
    for i, j in ((0, 1), (1, 2), (2, 3), (3, 4), (0, 0)):
        if i == j:
            p = [x ^ ((x & 1) << 1) for x in range(32)]
        else:
            p = [x ^ ((((x >> i) ^ (x >> j)) & 1)*((1 << i)+(1 << j))) for x in range(32)]
        q = forms[:, p]
        rows = np.stack([q[:, (1 << u)+(1 << v)] ^ q[:, 1 << u] ^ q[:, 1 << v]
                         for u, v in edges], axis=1)
        m = rows@(1 << np.arange(10))
        assert len(set(m)) == 1024
        yield m.tolist()


def orbits():
    pf = pfaffians()
    indices = np.arange(1024)
    remaining = {(i, int(j)) for i in indices
                 for j in indices[(pf == pf[i]) & (pf[i ^ indices] == pf[i])]}
    actions = list(maps())
    seen = set()
    ans = []
    while remaining:
        seed = min(remaining)
        todo = [seed]
        seen.add(seed)
        for i, j in todo:
            for f in actions:
                z = f[i], f[j]
                if z not in seen:
                    seen.add(z)
                    todo.append(z)
        assert all(z in remaining for z in todo)
        remaining.difference_update(todo)
        ans.append((tuple(map(int, seed)), len(todo)))
    return ans


def odd_classes(i, j):
    a = (affine[:, None, :] ^ forms[i]) + np.zeros((1, 64, 1), dtype=np.int64)
    b = (affine[None, :, :] ^ forms[j]) + np.zeros((64, 1, 1), dtype=np.int64)
    u = np.stack([a, b, 1 ^ a ^ b], axis=2).reshape(-1, 3, 32)
    u -= 2*u.prod(axis=1, keepdims=True)
    t = 1+4*u
    assert ((t*t).sum(axis=1) == 27).all()
    t[:, :, 0] = 0
    num = t@walsh
    allowed = ((num - num[:, :, :1]) % 32 == 0).all(axis=(1, 2))
    for idx in np.flatnonzero(allowed):
        x = num[idx]
        small = (-x[:, 0]) % 32
        for sig in product((0, -32), repeat=3):
            tot = small+sig
            if tot@tot != 859:
                continue
            s = (x+tot[:, None])//32
            assert (s @ walsh)[:, 1:].tolist() == t[idx, :, 1:].tolist()
            assert (s.sum(axis=1) == tot).all()
            yield (int(idx//64), int(idx % 64)), s


def case(seed, size):
    totals, budget, diag = Counter(), Counter(), Counter()
    examples = {}
    six = Counter()
    for key, s in odd_classes(*seed):
        sums = tuple(sorted(abs(int(x)) for x in s.sum(axis=1)))
        totals[sums] += 1
        excluded = tuple(i for i in [2, 3, 4] if (abs(s) == i).any())
        assert excluded and sums == (3, 3, 29)
        six[excluded] += 1
        e = (s+1) % 3-1
        e0 = e.sum(axis=1)
        need = int(e0@e0)
        budget[need] += 1
        peak = int(((e@walsh)**2).sum(axis=0).max())
        diag[peak] += 1
        examples.setdefault(peak, dict(affine=key, s=s.tolist(), totals=sums))
    return dict(seed=seed, orbit=size, totals=[(k, v) for k, v in sorted(totals.items())],
                order6_excluded_by=sorted(six.items()),
                central_energy=sorted(budget.items()), max_walsh_energy=sorted(diag.items()),
                count=sum(totals.values()), examples=examples)


def solve():
    assert __debug__
    even = [z for z in range(0, 30, 2) if (z*z+124) % 32 == 0 and z*z+124 >= 32*z]
    assert even == [2]
    fibers = {d: sorted({a+d*(12//d-2*j) for a in (-1, 1)
                         for j in range(12//d+1)}) for d in (4, 6)}
    assert min(x*x for x in fibers[4])*256 > 3328-12*124
    assert not {2, 3, 4} & {abs((u+v)//2) for u, v in product(fibers[6], repeat=2)}
    cases = [case(seed, size) for seed, size in orbits()]
    assert [row['count'] for row in cases] == [3072]*5+[768]
    assert sum(row['orbit'] for row in cases) == 17392
    basic = np.zeros((4, 32), dtype=np.int64)
    basic[:, 0] = [-3, -3, -3, 2]
    basic[2] += 1
    assert (((basic@walsh)**2).sum(axis=0) == np.array([863]+[31]*31)).all()
    assert ((basic*basic).sum() == 57 and ((basic+1) % 3-1).sum(axis=1).tolist() == [0, 0, 32, -1])
    return dict(source=sha256(Path(__file__).read_bytes()).hexdigest(), even=even,
                fibers=fibers, basic=basic.tolist(), cases=cases)


if __name__ == '__main__':
    result = solve()
    for row in result['cases']:
        print(row['seed'], row['orbit'], row['count'], row['totals'], row['max_walsh_energy'])
    Path(__file__).with_suffix('.json').write_text(json.dumps(result, indent=2)+'\n', encoding='utf8')
