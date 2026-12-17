"""Exact interpolation certificates for shortest characteristic vectors."""
from fractions import Fraction as F
from hashlib import sha256
from math import comb, prod
from pathlib import Path
import json


NODES18 = (1, 2, 3, 4, 5, 8, 10, 14, 17, 22, 26, 32, 37, 44, 50, 57, 65,
           73, 81, 89, 98, 108, 118, 128, 138, 149, 161, 173, 185, 198,
           212, 226, 242, 259, 277, 299, 326)
NODES19 = (1, 2, 3, 4, 5, 7, 10, 13, 17, 21, 26, 31, 36, 42, 49, 56, 63,
           71, 79, 87, 96, 105, 115, 125, 135, 146, 157, 168, 181, 193,
           207, 221, 236, 253, 271, 292, 319, 1600)


def interpolation(p, d, nodes, special):
    n = 4*p
    N = n-4*d
    D = N-2*d
    assert 0 < 12*d*p < p*p-1
    assert len(nodes) == d+1-special and tuple(sorted(set(nodes))) == nodes
    assert nodes[0] == 1 and nodes[-1] <= N//2
    x = [j*(N-j) for j in nodes]
    A = F(d*N*(N+2*d-3), 12)
    assert A == sum(i*(N-i) for i in range(d))+F(d*(D+1)*(D+2), 12)
    assert A == F(d*N*N, 4)-F(N*((N+1)*(N+2)-(D+1)*(D+2)), 24)
    B = A-sum(x)
    if special:
        # B - max(x) stays positive as N grows.
        assert B > max(x) and d*(2*N+2*d-3) > 12*(sum(nodes)+nodes[-1])
    weights = [prod(F(v, v-u) for v in x if v != u) for u in x]
    exact = [w*(1+u/B) if special else w for u, w in zip(x, weights)]
    assert all(0 < (-1)**i*w for i, w in enumerate(exact))
    for r in range(len(nodes)-special):
        assert sum(w*u**r for u, w in zip(x, exact)) == int(r == 0)
    if special:
        assert not sum(w*u**(d-1)*(u-A) for u, w in zip(x, exact))
    caps = [F((j+3)*comb(n+j-2, j-1), j*comb(N, j)) if j > 1 else 0
            for j in nodes]
    upper = sum(w*c for w, c in zip(exact[::2], caps[::2]))
    # When special, X_j/B decreases: B = a*N^2-b*N+c.
    if special:
        a, b, c = F(d, 12), sum(nodes)-F(d*(2*d-3), 12), sum(j*j for j in nodes)
        assert a*N*N-b*N+c == B
        for j in nodes:
            assert a*N**2 - 2*a*j*N + b*j-c > 0
    tight = sum(w*c for w, c in zip(weights[::2], caps[::2]))
    return dict(p=p, deficit=d, minimum=p*(p-d), degree=D, nodes=nodes,
                correction=special, B=str(B), weights=list(map(str, exact)),
                caps=list(map(str, caps)), upper=str(upper), uncorrected=str(tight),
                upper_millionths=(upper*10**6).__ceil__())


def small_check():
    # Check the alternating moments and the normalized palindromic basis.
    for N in (4, 12, 20):
        for r in range(N+3):
            v = sum((-1)**j*comb(N, j)*(2*j-N)**r for j in range(N+1))
            if r < N or r % 2:
                assert v == 0
            elif r == N:
                top = v
                assert top == 2**N*prod(range(1, N+1))
            else:
                assert 6*v == N*(N+1)*(N+2)*top
        for s in range(N//2+1):
            for j in range(N+1):
                den = prod(N-i for i in range(2*s))
                coef = prod(j*(N-j)-i*(N-i) for i in range(s))
                assert comb(N, j)*coef == den*(comb(N-2*s, j-s) if j >= s else 0)


def main():
    assert __debug__
    small_check()
    rows = []
    for d, nodes, special, base in ((36, NODES18, False, 838), (38, NODES19, True, 853)):
        for p in (base, 863):
            cert = interpolation(p, d, nodes, special)
            assert 0 < F(cert['uncorrected']) <= F(cert['upper']) < 1
            print(d, p, cert['minimum'], cert['upper_millionths'])
            rows.append(cert)
    output = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(), certificates=rows)
    Path(__file__).with_suffix('.json').write_text(json.dumps(output, indent=2)+'\n', encoding='utf8')


if __name__ == '__main__':
    main()
