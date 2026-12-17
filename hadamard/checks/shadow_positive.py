"""Exact certificates for the averaged shortest-shadow distance distribution."""
from fractions import Fraction as F
from hashlib import sha256
from math import comb, factorial
from pathlib import Path
import json


NODES = (1, 2, 3, 4, 5, 7, 10, 13, 16, 20, 24, 29, 35, 41, 47, 54, 61,
         68, 76, 84, 93, 102, 111, 121, 131, 142, 153, 164, 176, 189, 202,
         216, 231, 248, 266, 287, 314)
INDICES = (1, 8, 15, 24, 35, 52)


def differences(N, count):
    # (2 sinh(t/2))^N has second derivative (N/2)^2 times itself
    # plus N(N-1) times the corresponding series for N-2.
    values = [1] + [0]*count
    for k in range(1, N//2+1):
        for i in range(1, count+1):
            values[i] += k*k*values[i-1]
    return values


def zonal(n, N, h, count):
    a = [F(1)]
    for r in range(1, count+1):
        a.append(-a[-1]*F((h-2*r+2)*(h-2*r+1)*N**2, 8*r*(n+2*h-2*r-2)))
    return a


def moments(n, d, indices):
    N = n-4*d
    D = N-2*d
    V = differences(N, max(indices))
    rows = []
    for i in indices:
        h = D+2*i
        z = zonal(n, N, h, i)
        t = [sum(z[r]*V[a-r] for r in range(a+1)) for a in range(i+1)]
        rows.append([sum((-1)**(k-s)*comb(k, s)*(N//2)**(2*s)*t[i+k-d-s]
                         for s in range(min(k, i+k-d)+1)) for k in range(d+1)])
    return rows


def solve(rows):
    size = len(rows)
    a = [list(map(F, row)) + [F(k == 0)] for k, row in enumerate(zip(*rows, strict=True))]
    assert len(a) == size
    for i in range(size):
        j = next(j for j in range(i, size) if a[j][i])
        a[i], a[j] = a[j], a[i]
        for j in range(i+1, size):
            if a[j][i]:
                q = a[j][i]/a[i][i]
                for k in range(i, size+1):
                    a[j][k] -= q*a[i][k]
    w = [0]*size
    for i in reversed(range(size)):
        w[i] = (a[i][-1]-sum(a[i][j]*w[j] for j in range(i+1, size)))/a[i][i]
    for k in range(size):
        assert sum(v*row[k] for v, row in zip(w, rows)) == int(k == 0)
    return w


def certificate(d, nodes=NODES, indices=None):
    n = 3452
    N = n-4*d
    if indices is None:
        indices = INDICES[:d+1-len(nodes)]
    assert 12*d*863 < 863**2-1 and d % 2 == 0
    assert len(nodes)+len(indices) == d+1
    assert nodes == tuple(sorted(set(nodes))) and nodes[0] == 1 and nodes[-1] <= N//2
    rows = [[(j*(N-j))**k for k in range(d+1)] for j in nodes]
    rows.extend(moments(n, d, indices))
    w = solve(rows)
    c = w[len(nodes):]
    assert all(q <= 0 or i == 1 for q, i in zip(c, indices))
    mass = [max(0, v)*F(comb(n+j-2, j-1), comb(N, j)) if j > 1 else F(0)
            for j, v in zip(nodes, w)]
    factors = {
        'A3': [1+F(3, j)*F(3, 4)**(j-1) for j in nodes],
        'no_A3': [1/(1-F(2, 3)**j) for j in nodes]
    }
    costs = {key: sum(a*b for a, b in zip(mass, factor)) for key, factor in factors.items()}
    assert all(0 < cost < 1 for cost in costs.values())
    return dict(p=n//4, deficit=d, threshold=(n//4)*(N//4), N=N, D=N-2*d,
                nodes=nodes, indices=indices, weights=list(map(str, w[:len(nodes)])),
                coefficients=list(map(str, c)), costs={k: str(v) for k, v in costs.items()},
                upper_millionths={k: (v*10**6).__ceil__() for k, v in costs.items()})


def self_test():
    for N in (4, 12, 20, 36):
        for i, value in enumerate(differences(N, 8)):
            assert value*factorial(N) == sum((-1)**j*comb(N, j)*(j-N//2)**(N+2*i)
                                            for j in range(N+1))
    n, d = 44, 4
    N = n-4*d
    indices = (0, 1, 2, 4, 7)
    for i, row in zip(indices, moments(n, d, indices)):
        h = N-2*d+2*i
        terms = zonal(n, N, h, h//2)
        for k, entry in enumerate(row):
            assert entry*factorial(N) == sum(
                (-1)**j*comb(N, j)*(j*(N-j))**k*sum(
                    a*(j-N//2)**(h-2*r) for r, a in enumerate(terms)) for j in range(N+1))


def main():
    assert __debug__
    self_test()
    certs = [certificate(d) for d in (40, 42)]
    for row in certs:
        print(row['deficit'], row['threshold'], row['upper_millionths'])
    out = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(), certificates=certs)
    Path(__file__).with_suffix('.json').write_text(json.dumps(out, indent=2)+'\n', encoding='utf8')


if __name__ == '__main__':
    main()
