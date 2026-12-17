"""Integer certificates only: no assumption that the skew slots can be synthesized."""
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json

from quarters import spectra


def prime(n):
    return n == 2 or (n > 2 and n % 2 == 1 and
                      all(n % x for x in range(3, isqrt(n)+1, 2)))


def words(length):
    # A longest word of length > 1 must occur at least twice.
    return length if length <= 1 else 2 + length % 2


def slots(table):
    # Two separately coded signs per cell, two skew shifts per word.
    return [4*sum(words(v) for i, row in enumerate(table)
                  for j, v in enumerate(row) if group in (i, j))
            for group in range(4)]


def check_shifts(K, table, rows, cols):
    u, _, x, _ = rows
    y0, y1, Y, _ = cols
    assert rows == [u, u, x, x] and cols == [y0, y1, Y, Y]
    assert min(y0, y1, x) > 4 and Y > u+3 and u > y1+3 and u >= x
    assert u % 2 == x % 2 == 1 and (y1-y0) % 2 == 0
    delta = (y1-y0)//2
    balanced = [[y0, delta, Y-x, 0], [0, y1-delta, 0, Y-x],
                [0, 0, x, 0], [0, 0, 0, x]]
    assert min(map(min, balanced)) >= 0
    assert list(map(sum, balanced)) == rows and list(map(sum, zip(*balanced))) == cols
    greedy, alternative = slots(table), slots(balanced)
    outgoing = (u, u-y0, u-y1)
    incoming = (y0, y1, Y, Y-x)
    gap = min(abs(a-b) for a in outgoing for b in incoming)
    if gap <= 4:
        return None
    assert min(max(greedy), max(alternative)) >= 28
    if K >= 64:
        assert delta % 2 == 0 and max(alternative) == 28
    k = K.bit_length()-1
    assert K == 2**k
    return dict(greedyLowerBounds=greedy, alternativeTable=balanced,
                alternativeLowerBounds=alternative, cutGap=gap,
                allTablesLowerBound=28, withoutCoreUpperBound=2*k+2,
                dimensionUpperBound=2*k, impossibleForEveryTable=28 > 2*k)


def certify(K, D, z, witness=False):
    assert K >= 32 and not (K & (K-1)) and D >= 0 and D % 2 == 0
    assert z >= 3 and z % 2 == 1
    F = 32*K
    P = 1+K+F*D
    A, B = 3*K//16+(6*K-4)*D, K//32+(K+1)*D
    assert (A-2*B) % 4 == 0
    x = D+P*z
    Y = x+(A-2*B)//4+(P+1)*(z+1)//2
    M = B+P*x+Y
    n = 4*(7*K//2-1+F*M)
    u = x+z+1
    rows = [u, u, x, x]
    cols = [M-A-P*u, M-P*u, Y, Y]
    assert min(rows+cols) >= 0 and sum(rows) == sum(cols)
    table = [[0]*4 for _ in range(4)]
    rem = cols[:]
    for i, r in enumerate(rows):
        for j in range(4):
            table[i][j] = min(r, rem[j])
            r -= table[i][j]
            rem[j] -= table[i][j]
    assert list(map(sum, table)) == rows and list(map(sum, zip(*table))) == cols
    shifts = check_shifts(K, table, rows, cols)
    s = [F*u+6*K-4, F*u, 0, 0]
    cv, av = spectra(K, P)
    # Accumulate the actual eigenvalue polynomials of the individual list letters.
    contrasts, lines = [4*w for w in cv], [4*w for w in av]
    mixed = [0]*4
    length = 0
    for i in range(4):
        for j in range(4):
            for sign in (-1, 1):
                length += table[i][j]
                mult = 4*K*table[i][j]
                contrasts[i] += mult*16*P
                contrasts[j] += mult*16
                lines[j] += mult*16
                if i == j:
                    mixed[i] += mult*32*sign
    for j in (2, 3):
        length += 2*z
        lines[j] += 4*K*(2*z)*(4*P)**2
    q = 1+2*length
    h = 2*K*q
    assert contrasts == [n]*4 and mixed == [0]*4
    assert lines == [n-4*P*v for v in s]
    assert n == 4*P*h+sum(s) and s[1]-h == 14*K and s[0]-h == 20*K-4
    assert n % 8 == 4 and all(v % 4 == 0 for v in s)
    if witness:
        assert prime(P) and P % 4 == 1
        assert prime(s[0]-1) and prime(4*u-1) and s[1] == 8*K*(4*u)
        assert shifts and shifts["impossibleForEveryTable"]
        return dict(K=K, D=D, z=z, P=P, n=n, q=q, h=h, width=s[:2],
                    sumWidths=sum(s), candidateRows=4*P*h,
                    testedPrimes=[P, s[0]-1, 4*u-1], walshMultiplier=8*K,
                    pairedTable=table, rankOneMultiplicities=[0, 0, 2*z, 2*z],
                    contrasts=contrasts, mixed=mixed, lines=lines, shiftBounds=shifts,
                    belowTwoThirds=sum(s)**3 < n**2)


if __name__ == "__main__":
    cases = [(32, 4, 11), (64, 394, 15), (128, 38, 17), (256, 382, 11),
             (512, 32, 9), (1024, 22, 5)]
    count = 0
    for k in range(5, 16):
        for D in (0, 2, 4, 10, 38, 108, 2**40):
            for z in (3, 5, 15, 101, 2**21+1):
                certify(2**k, D, z)
                count += 1
    out = dict(inputs={f:sha256(Path(__file__).with_name(f).read_bytes()).hexdigest()
                       for f in ("ledger.py", "quarters.py")},
               arithmeticCases=count,
               examples=[certify(*a, witness=True) for a in cases],
               scope="Arithmetic targets only. Separate complementary lists per sign and cell "
                     "with pairwise cross cancellation are impossible for all six margins. "
                     "Slot lower bounds are necessary, not sufficient. No row-count theorem.")
    Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2)+"\n", encoding="utf8")
    print(count, "integer tests,", len(cases), "prime triples")
    for m in out["examples"]:
        print(m["P"], m["n"], m["sumWidths"], m["belowTwoThirds"], m["shiftBounds"])
