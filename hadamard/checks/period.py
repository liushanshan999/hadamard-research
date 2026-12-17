"""Exact bounded checks for the eight-class period identities."""
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import numpy as np


def prime(n):
    if n < 2:
        return False
    d = 2
    while d*d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def main():
    eye = np.eye(8, dtype=np.int64)
    t = np.roll(eye, -1, axis=0)
    t[-1] *= -1
    d = np.diag((-1)**np.arange(8))
    ti = t.T
    t2, tm2 = t@t, ti@ti
    k2, km2 = t2, tm2
    t3, tm3 = t2@t, tm2@ti
    t4 = t3@t
    vectors = 0
    roots = []
    for a,b,c,e in product(range(-4,5), repeat=4):
        w = a*(t+ti)+b*(t2-tm2)+c*(t3+tm3)+e*t4
        k = d@w
        norm = 2*(a*a+b*b+c*c)+e*e
        quad = a*a-c*c+2*a*c+2*b*e
        assert np.array_equal(k.T, -k)
        assert np.array_equal(k.T@k, norm*eye+quad*(k2+km2))
        vectors += 1
        if quad == 0 and prime(norm) and norm % 16 == 7:
            roots.append((a,b,c,e,norm))

    eq_solutions = []
    for a,b,c,e in product(range(-10,11), repeat=4):
        if a+2*b+2*c-e == 0 and 4*b+c-e == 0 and a+4*b-c == 0:
            eq_solutions.append((a,b,c,e))
            assert (b,c,e) == (-a,-3*a,-7*a)
            assert 2*(a*a+b*b+c*c)+e*e == 71*a*a
    assert eq_solutions

    pair_checks = 0
    for v in roots:
        a,b,c,e,p = v
        for A,B,C,D,_ in roots:
            h = (a+c)*(A+C)-2*c*C+b*D+B*e
            x = (B*a-b*A, B*b-b*B, B*c-b*C, B*e-b*D)
            qx = x[0]**2-x[2]**2+2*x[0]*x[2]+2*x[1]*x[3]
            qv = a*a-c*c+2*a*c+2*b*e
            qV = A*A-C*C+2*A*C+2*B*D
            assert qx == B*B*qv+b*b*qV-2*b*B*h
            pair_checks += 1

    src = Path(__file__)
    result = dict(
        scope="Bounded exact checks of symbolic identities; the asymptotic counting proof is in notes/period.md.",
        coefficientBox=[-4,4],
        checkedPeriodVectors=vectors,
        primeNormSolutions=len(roots),
        polarPairChecks=pair_checks,
        fixedTableSolutions=len(eq_solutions),
        smallPrimePeriodParameters=sorted({x[-1] for x in roots}),
        sourceSHA256=sha256(src.read_bytes()).hexdigest(),
    )
    src.with_suffix(".json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    print(result)


if __name__ == "__main__":
    main()
