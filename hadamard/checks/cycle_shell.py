"""Integer certificates for small roots and the two fourth-shell bounds."""
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path
from unittest.mock import patch
import json

import shell3
import shell4


def small_spectra():
    types = [v for v in shell4.small_types() if v[0].startswith(('A1.', 'A2.', 'A3.'))]
    with patch.object(shell3, 'types', lambda: types):
        table = shell3.table()
    assert len(table) == 67 and max(v for _, v in table) == F(1, 3)
    return [(names, str(ratio)) for names, ratio in table]


def gaps(p, use_lines):
    n = 4*p
    d = n-96
    t = 61*n*n if use_lines else 3*comb(n+2, 3)
    a, b, q = shell4.moments(n, 0, t)
    c = -q if use_lines else p*b-p*p*a+2*n*p**3-p**4
    return b, c, c*d*d-2**48*(d+3*n)


def differences(base, lines):
    data = [gaps(p, lines) for p in range(base, base+9)]
    out = []
    for column in zip(*data):
        a = list(column)
        row = []
        for _ in range(7):
            row.append(a[0])
            a = [y-x for x, y in zip(a, a[1:])]
        assert a == [0, 0] and row[0] > 0 and min(row) >= 0
        out.append(row)
    assert gaps(base-1, lines)[2] < 0
    for p in (base, base+8, 863, 4099, 99991):
        assert tuple(sum(x*comb(p-base, j) for j, x in enumerate(r)) for r in out) == gaps(p, lines)
    return dict(base=base, coefficients=out, at_863=gaps(863, lines))


def orbit(p):
    x = [min(i, p-i) for i in range(p)]
    assert 4*sum(x) == p*p-1 and 12*sum(i*i for i in x) == p*(p*p-1)
    assert 6*sum(i*(p-i) for i in range(p)) == p*(p*p-1)
    lower = sum(p+3-4*j for j in range(1, (p+1)//4+1))
    assert lower*8 == (p+1)**2-(4 if p%4 == 1 else 0) >= p*p-1
    pairs = []
    for a in range(2, (p+1)//2):
        diffs = [abs(x[i]-x[i*a%p]) for i in range(p)]
        assert all(v == min(x[i*(a-1)%p], x[i*(a+1)%p]) for i, v in enumerate(diffs))
        pairs.append(sum(diffs))
    assert min(pairs) >= lower
    return dict(prime=p, lower_sum=lower, minimum_sum=min(pairs), ratios=len(pairs))


if __name__ == '__main__':
    assert __debug__
    shell4.verify_series(3452)
    data = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
                inputs={Path(m.__file__).name: sha256(Path(m.__file__).read_bytes()).hexdigest()
                        for m in (shell3, shell4)},
                orbits=[orbit(p) for p in (307, 313, 419, 863)],
                spectra=small_spectra(),
                interpolation=differences(416, False), lines=differences(304, True))
    print(data['orbits'], data['lines'], data['interpolation'])
    Path(__file__).with_suffix('.json').write_text(json.dumps(data, indent=2)+'\n', encoding='utf8')
