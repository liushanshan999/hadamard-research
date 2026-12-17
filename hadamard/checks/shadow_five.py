"""Lower bounds on the fifth distance layer in the first undecided case."""
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path
import json

import shadow_positive as sp


NODES = (1, 2, 3, 4, 5, 6, 8, 11, 15, 18, 22, 27, 32, 37, 43, 49, 56, 63,
         70, 78, 86, 94, 103, 112, 121, 131, 141, 152, 163, 174, 186, 199,
         212, 226, 241, 257, 275, 296, 322)
INDICES = (1, 6, 15, 24, 35, 50)


def certificate(nodes=NODES, indices=INDICES):
    p, d = 863, 44
    n, N = 4*p, 4*(p-d)
    assert 12*d*p < p*p-1 and len(nodes)+len(indices) == d+1
    assert tuple(sorted(set(nodes))) == nodes and nodes[0] == 1 and nodes[-1] < N//2
    rows = [[(j*(N-j))**k for k in range(d+1)] for j in nodes]
    rows.extend(sp.moments(n, d, indices))
    w = sp.solve(rows)
    assert all(c <= 0 or i == 1 for i, c in zip(indices, w[len(nodes):]))
    w5 = w[nodes.index(5)]/comb(N, 5)
    assert w5 > 0
    results = {}
    for name, factor in (
        ('A3', lambda j: 1+F(3, j)*F(3, 4)**(j-1)),
        ('no_A3', lambda j: 1/(1-F(2, 3)**j)),
        ('rootless', lambda j: 1)
    ):
        cost = sum(v*factor(j)*F(comb(n+j-2, j-1), comb(N, j))
                   for j, v in zip(nodes, w) if v > 0 and j not in (1, 5))
        assert 0 < cost < 1
        lower = (1-cost)/w5
        count = (lower/p).__ceil__()*2*p
        assert w5*(lower.__ceil__()-1)+cost < 1 <= w5*lower.__ceil__()+cost
        results[name] = dict(cost=str(cost), upper_millionths=(cost*10**6).__ceil__(),
                             mean_lower=str(lower), max_lower=lower.__ceil__(),
                             norm_five_lower=count)
    return dict(p=p, deficit=d, threshold=p*(p-d), N=N, D=N-2*d,
                nodes=nodes, indices=indices, weights=list(map(str, w[:len(nodes)])),
                coefficients=list(map(str, w[len(nodes):])), cases=results)


def main():
    assert __debug__
    sp.self_test()
    data = certificate()
    data['sources'] = {f.name: sha256(f.read_bytes()).hexdigest()
                       for f in (Path(__file__), Path(sp.__file__))}
    for case, r in data['cases'].items():
        print(case, r['upper_millionths'], r['max_lower'], r['norm_five_lower'])
    Path(__file__).with_suffix('.json').write_text(json.dumps(data, indent=2)+'\n', encoding='utf8')


if __name__ == '__main__':
    main()
