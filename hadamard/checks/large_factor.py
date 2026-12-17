"""An independent finite-field reconstruction for n=mp, p>2m.

Full rank is a sufficient computational test, not an assumption of rigidity.
"""
from hashlib import sha256
import json
from math import gcd
from pathlib import Path

from reflection_pair import direct_correlations, doubling, gram_check, recover, row
from twin_completion import factorization, mod_product, pair, turyn


def reconstruction(a, p):
    n = len(a)
    m = n//p
    assert n % p == 0 and p > 2*m and m % 2 and a[1:] == a[:0:-1]
    w = [-x for x in direct_correlations(a)]
    w[0] += 2*n-1
    exp, v = (p+1)//2, [1]+[0]*(n-1)
    while exp:
        if exp & 1:
            v = mod_product(v, w, p)
        exp //= 2
        if exp:
            w = mod_product(w, w, p)

    # If F exists, v = F^p F. Search for a reflection-invariant multiplier
    # U supported on multiples of p with F = U v, lifting u_i u_j to variables.
    size = m//2+1
    indices = [(i, j) for i in range(size) for j in range(i, size)]
    report = {"p": p, "m": m, "unknown_products": len(indices)}
    pivots, forms = {}, []
    for x in range(n):
        u = [v[x]] + [(v[x-p*i]+v[(x+p*i) % n]) % p for i in range(1, size)]
        forms.append(u)
        eq = [(1+(i != j))*u[i]*u[j] % p for i, j in indices] + [int(x != 0)]
        for k in range(len(indices)):
            if not eq[k]:
                continue
            if k in pivots:
                eq = [(b-eq[k]*c) % p for b, c in zip(eq, pivots[k])]
                continue
            inv = pow(eq[k], -1, p)
            pivots[k] = [b*inv % p for b in eq]
            break
        else:
            if eq[-1]:
                return None, {**report, "status": "inconsistent-auxiliary-system"}
    report["rank"] = len(pivots)
    if len(pivots) < len(indices):
        return None, {**report, "status": "underdetermined"}
    values = [0]*len(indices)
    for k in reversed(range(len(indices))):
        eq = pivots[k]
        values[k] = (eq[-1]-sum(x*y for x, y in zip(eq, values))) % p
    mat = [[0]*size for _ in range(size)]
    for (i, j), b in zip(indices, values):
        mat[i][j] = mat[j][i] = b
    for k in range(size):
        if mat[k][k]:
            break
    root = next((x for x in range(1, p) if x*x % p == mat[k][k]), None)
    if root is None:
        return None, {**report, "status": "no-square-pivot"}
    coeffs = [x*pow(root, -1, p) % p for x in mat[k]]
    if any(coeffs[i]*coeffs[j] % p != mat[i][j] for i, j in indices):
        return None, {**report, "status": "not-rank-one"}
    f = [sum(x*y for x, y in zip(coeffs, u)) % p for u in forms]
    assert f[0] == 0 and set(f[1:]) <= {1, p-1}
    f = [0]+[1 if x == 1 else -1 for x in f[1:]]
    target = [2*n-1]+[0]*(n-1)
    if [x+y for x, y in zip(direct_correlations(a), direct_correlations(f))] != target:
        return None, {**report, "status": "failed-integer-check"}
    return pair(f), {**report, "status": "recovered", "coefficients": coeffs}


def witness(q):
    a, reference, _, _ = turyn(q)
    n = len(a)
    p = max(factorization(n))
    assert p > 2*(n//p) and gcd(p, n//p) == 1
    actual, report = reconstruction(a, p)
    h = len(doubling(n))
    report.update(q=q, n=n, order=4*n, H=h, predicted_mod16=1 << (h-1))
    if actual is not None:
        assert actual == pair(reference)
        i, j = actual
        report["gram_off_diagonal_pairs"] = gram_check([a, a, row(i, n), row(j, n)])
    if h <= 11:
        candidates, _, exact = recover(a, a)
        assert len(candidates) == report["predicted_mod16"] and exact == {pair(reference)}
        report["enumerated_mod16"] = len(candidates)
        report["enumerated_exact"] = len(exact)
    return report


def solve():
    results = [witness(q) for q in (41, 101, 109, 257, 409, 433, 521, 557, 761, 773, 929)]
    return {"source_sha256": {name: sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                              for name in ("large_factor.py", "twin_completion.py",
                                           "reflection_pair.py", "colour_lift.py", "moment_orbits.py")},
            "known_inputs": results}


if __name__ == "__main__":
    assert __debug__
    data = json.dumps(solve(), ensure_ascii=False, indent=2)+"\n"
    Path(__file__).with_suffix(".json").write_text(data, encoding="utf-8")
    print(data, end="")
