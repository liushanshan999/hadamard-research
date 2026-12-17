"""Exact polynomial, moment and counting certificates for punctured tail rows."""
from fractions import Fraction
from hashlib import sha256
import json
from math import comb, factorial, isqrt, prod
from pathlib import Path


COEFF = (
    -287, 7819, -200509, 2833626, -25691672, 158185001, -707713348,
    2456854440, -6871846314, 15807393061, -30221367439, 48215131034,
    -64132745115, 70744896902, -64072527610, 46893131976, -27071545869,
    11875669384, -3722517188, 743146912, -71039449,
)
J = 20
GAUSS = [prod(range(1, 2*j, 2)) for j in range(J+1)]
DEN = 10**6*GAUSS[-1]
NUM = [c*(GAUSS[-1]//g) for c, g in zip(COEFF, GAUSS)]
START = 863
TARGET = Fraction(5486, 100000)


def shift(poly, a):
    """Coefficients of p(a+x), in ascending order."""
    return [sum(c*comb(j, k)*a**(j-k) for j, c in enumerate(poly) if j >= k)
            for k in range(len(poly))]


def interval(poly, a, b, den):
    """Return coefficients after t=(a+b*x)/(den*(1+x)), clearing denominators."""
    degree = len(poly)-1
    scaled = [c*den**(degree-j) for j, c in enumerate(poly)]
    local = shift(scaled, a)
    return [sum(comb(degree-j, k-j)*(b-a)**j*local[j] for j in range(k+1))
            for k in range(degree+1)]


def certify(poly, a, b, den=1):
    co = interval(poly, a, b, den)
    if min(co) > 0:
        return [dict(left=str(Fraction(a, den)), right=str(Fraction(b, den)), minimum=min(co))]
    assert co[0] > 0 and co[-1] > 0 and den < 2**20, (a, b, den)
    return certify(poly, 2*a, a+b, 2*den) + certify(poly, a+b, 2*b, 2*den)


def polynomial_proof():
    gap = [0]*(2*J+1)
    for j in range(J+1):
        gap[2*j] = -(2**j)*NUM[j]
    small = certify(gap, 0, 1)
    for i, c in enumerate((2, -4, 2)):
        gap[i] += DEN*c
    middle = certify(gap, 1, 8)
    tail = shift(gap, 8)
    assert min(tail) > 0
    return dict(coefficients=COEFF, scale=DEN, intervals=small+middle, tail_at_8=tail)


def moments(d):
    """Raw even moments of the Fourier sum as polynomials in n for order d."""
    kappa = [0]
    cumulants = [None]
    rows = [[1]]
    for j in range(1, J+1):
        kappa.append(1-sum(comb(2*j-1, 2*r-1)*kappa[r] for r in range(1, j)))
        b = sum(comb(2*j, j+t) for t in range(-j, j+1) if t % d == 0)
        assert b % 2 == 0
        cumulants.append((-kappa[j]*(4**j//2), kappa[j]*(b//2)))
        row = [0]*(j+1)
        for r in range(1, j+1):
            c0, c1 = cumulants[r]
            weight = comb(2*j-1, 2*r-1)
            for h, z in enumerate(rows[j-r]):
                row[h] += weight*c0*z
                row[h+1] += weight*c1*z
        rows.append(row)
    return rows


def average_proof(d):
    rows = moments(d)
    # DEN * n^J * (E[P(S)] - TARGET).
    gap = [0]*(J+1)
    for j, row in enumerate(rows):
        for h, x in enumerate(row):
            gap[J-j+h] += NUM[j]*x
    assert DEN % TARGET.denominator == 0
    gap[J] -= DEN*TARGET.numerator//TARGET.denominator
    coeff = shift(gap, START)
    assert min(coeff) > 0, d
    return dict(order=d if d <= J else ">20", shifted=coeff)


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def independent(n, d):
    """Direct product of even moment generating series modulo a large prime power."""
    assert n % d == 0
    p = max(1, (2*J)//d)*d+1
    while p <= 2*J or not prime(p):
        p += d
    root = next(x for x in range(2, p) if pow(x, d, p) == 1
                and all(pow(x, j, p) != 1 for j in range(1, d) if d % j == 0))
    modulus, exponent = p, 1
    while modulus <= (n-1)**(2*J):
        modulus *= p
        exponent += 1
    root = pow(root, modulus//p, modulus)
    assert pow(root, d, modulus) == 1
    assert all(pow(root, j, p) != 1 for j in range(1, d))
    inv = [pow(factorial(2*j), -1, modulus) for j in range(J+1)]
    acc = [1]+[0]*J
    for i in range(1, n//2+1):
        a = (pow(root, i, modulus)+pow(root, -i, modulus)) % modulus
        factor = [pow(a, 2*j, modulus)*inv[j] % modulus for j in range(J+1)]
        acc = [sum(acc[j-h]*factor[h] for h in range(j+1)) % modulus for j in range(J+1)]
    exact = [v*factorial(2*j) % modulus for j, v in enumerate(acc)]
    rows = moments(d)
    assert all(sum(x*n**i for i, x in enumerate(row)) == v for row, v in zip(rows, exact))
    return dict(n=n, order=d, prime=p, exponent=exponent, root=root, even_moments=exact)


def count_863():
    n = START
    m = n//2
    assert prime(n)
    sums = [abs(2*(2*j-m)) for j in range(m+1)]
    cap = max(t for t in sums if t*t <= 2*n-1)
    assert cap == 38
    zero = Fraction(sum(comb(m, j)*max(0, t-cap)**2 for j, t in enumerate(sums)), n*2**m)
    assert zero > Fraction(36, 100)
    rate = ((n-1)*TARGET+Fraction(36, 100))/8
    partial = sum(rate**j/factorial(j) for j in range(18))
    assert partial > 386
    return dict(n=n, zero_cap=cap, zero_excess=str(zero), rate=str(rate),
                exp_partial_sum_degree17=str(partial), strict_bound="1/386",
                directions_at_most=2**430//386)


def solve():
    assert len(COEFF) == J+1
    orders = list(range(3, J+2, 2))
    return dict(source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                polynomial=polynomial_proof(), threshold=START, target=str(TARGET),
                moments=[average_proof(d) for d in orders],
                independent=[independent(d, d) for d in orders]+[independent(START, START)],
                order3452=count_863())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    data = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf8")
    print("intervals", len(data["polynomial"]["intervals"]), "order classes", len(data["moments"]))
    print("independent moment checks", len(data["independent"])*(J+1))
    print(data["order3452"])
