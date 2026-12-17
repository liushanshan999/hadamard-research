"""Finite integer checks for the mod-eight count on exact row-sum shells."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement, product
import json
from math import comb, factorial, isqrt, prod
from pathlib import Path


def correlation(row, t):
    return sum(a*b for a, b in zip(row, row[t:]+row[:t], strict=True))


def project(row, d):
    return tuple(sum(row[j::d]) for j in range(d))


def counterexample():
    n = 9
    rows = list(product((1, -1), repeat=n))
    front = [a for a in rows if project(a, 3) == (3, -3, -3)]
    last = [a for a in rows if project(a, 3) == (-1, -1, -1)]
    assert len(front) == 1 and len(last) == 27
    residuals = Counter()
    for group in product(front, front, front, last):
        assert sum(sum(x)**2 for x in group) == 4*n
        for d in (1, 3, 9):
            error = [(sum(correlation(project(x, d), t) for x in group)
                      - 4*n*(t == 0)) % 8 for t in range(d)]
            if d < n:
                assert not any(error)
            else:
                assert any(error)
                residuals[tuple(error[1:5])] += 1
    assert sum(residuals.values()) == 27
    return dict(n=n, front_count=len(front), last_count=len(last), shell_and_quotients=27,
                full_mod8_count=0, residuals_on_lags_1_to_4=[
                    dict(values=r, multiplicity=v) for r, v in sorted(residuals.items())])


def five_power(k):
    n, root = 5**(4*k+2), 5**(2*k+1)
    d, extra = n//5, (root-5)//8
    half, mixed = (d-1)//2, d-1-extra
    assert root**2 == n and root == 5+8*extra
    front = (1,)*(half+1)+(-1,)*half
    f = (0,)+tuple(1 if min(i, d-i) <= half//2 else -1 for i in range(1, d))
    assert sum(f) == 0 and all(f[i] == f[-i] for i in range(d))
    raw = [front, front, (1,)+f[1:], (1,)+tuple(-v for v in f[1:])]
    coarse = []
    for row in raw:
        assert sum(row) == 1
        plus = [j for j, x in enumerate(row) if x == 1]
        change = set(plus[:half-extra])
        modified = tuple(3 if x == -1 else -3 if j in change else 5
                         for j, x in enumerate(row))
        assert sum(modified) == root
        assert all((v-5*x) % 8 == 0 for v, x in zip(modified, row, strict=True))
        assert sum(abs(v) == 3 for v in modified) == mixed
        coarse.append(modified)
    divisors = [5**j for j in range(4*k+2)]
    for e in divisors:
        rows = [project(row, e) for row in coarse]
        for t in range(e):
            assert (sum(correlation(row, t) for row in rows)-4*n*(t == 0)) % 8 == 0
    energy = sum(correlation(row, 0) for row in coarse)
    assert energy != 4*n
    # Lag d acts inside each five-point line by a cyclic shift of one.
    choices, local = {}, {}
    for v in {x for row in coarse for x in row}:
        lines = [line for line in product((1, -1), repeat=5) if sum(line) == v]
        assert len(lines) == (1 if abs(v) == 5 else 5)
        scores = {correlation(line, 1) for line in lines}
        assert len(scores) == 1
        choices[v], local[v] = len(lines), scores.pop()
    at_d = []
    for row in coarse:
        assert prod(choices[v] for v in row) == 5**mixed
        at_d.append(sum(local[v] for v in row))
    assert at_d == [n-4*mixed]*4 and sum(at_d) % 8 == 4
    return dict(k=k, n=n, d=d, extra=extra, row_sum=root, proper_divisors=divisors,
                fibre_per_row=dict(base=5, exponent=mixed), line_choices=choices,
                line_lag_one=local, quotient_zero_energy=energy, exact_target=4*n,
                lag_d_per_row=at_d[0], lag_d_total_mod8=sum(at_d) % 8)


def transform(a):
    # Unnormalized Walsh sum indexed by bit masks.
    values = list(a)
    step = 1
    while step < len(values):
        for start in range(0, len(values), 2*step):
            for j in range(start, start+step):
                u, v = values[j], values[j+step]
                values[j], values[j+step] = u+v, u-v
        step *= 2
    return values


def outputs(n):
    full = (1 << n)-1
    m = n//2
    hist = {s: [0]*(1 << m) for s in range(-n, n+1, 2)}
    signatures = []
    for y in range(1 << n):
        row = tuple(1-2*((y >> i) & 1) for i in range(n))
        x = y ^ full if y.bit_count() % 2 else y
        raw = binary = 0
        for t in range(1, m+1):
            a = correlation(row, t)
            assert (n-a) % 4 == 0
            raw |= ((n-a)//4 % 2) << (t-1)
            rotated = (x >> t) | ((x << (n-t)) & full)
            binary |= ((rotated & x).bit_count() % 2) << (t-1)
        assert raw == binary and raw.bit_count() % 2 == comb(x.bit_count(), 2) % 2
        hist[sum(row)][raw] += 1
        signatures.append(raw)
    for s, bins in hist.items():
        assert bins == hist[-s] and sum(bins) == comb(n, (n-s)//2)
    return hist, signatures


def row_reduce(rows, n):
    # Reduced rows, so equal cyclic images have the same dictionary key.
    rows = list(rows)
    rank = 0
    for j in range(n):
        bit = 1 << j
        pivot = next((i for i in range(rank, len(rows)) if rows[i] & bit), None)
        if pivot is not None:
            rows[pivot], rows[rank] = rows[rank], rows[pivot]
            for i in range(len(rows)):
                if i != rank and rows[i] & bit:
                    rows[i] ^= rows[rank]
            rank += 1
    assert not any(rows[rank:])
    return tuple(rows[:rank])


def codewords(basis):
    words = [0]
    for row in basis:
        words += [x ^ row for x in words]
    return set(words)


def check_code(basis, n):
    full = (1 << n)-1
    image = codewords(basis)
    assert len(image) == 1 << len(basis)
    assert all(x.bit_count() % 2 == 0 for x in image)
    assert all(((x << 1) & full | (x >> (n-1))) in image for x in image)
    extended = image | {x ^ full for x in image}
    assert len(extended) == 2*len(image)
    distance = min(x.bit_count() for x in extended if x)
    assert distance*(len(basis)+1) >= n
    # Every cyclic translate of the pivot positions is an information set.
    generators = row_reduce((*basis, full), n)
    d = len(generators)
    mask = sum(row & -row for row in generators)
    assert d == len(basis)+1 and mask.bit_count() == d
    for _ in range(n):
        assert len(row_reduce((row & mask for row in generators), n)) == d
        mask = ((mask << 1) & full) | (mask >> (n-1))
    weights = Counter(x.bit_count() for x in extended)
    for a, b in ((1, 1), (1, 2), (2, 3), (9, 10)):
        assert sum(v*a**(d*j)*b**(d*(n-j)) for j, v in weights.items()) <= (a**n+b**n)**d
    return image, distance


def krawtchouk(n):
    table = []
    for j in range(n+1):
        row = []
        for w in range(n+1):
            coefficient = sum((-1)**i*comb(j, i)*comb(n-j, w-i)
                              for i in range(max(0, w-n+j), min(w, j)+1))
            assert coefficient**2*n**n <= (1 << (2*n))*j**j*(n-j)**(n-j)
            row.append(coefficient)
        table.append(row)
    return table


def orbits(n):
    left = set(range(1, n//2+1))
    lengths = []
    while left:
        start = min(left)
        x = start
        h = 0
        while x in left:
            left.remove(x)
            y = 2*x % n
            x = min(y, n-y)
            h += 1
        assert x == start
        lengths.append(h)
    assert sum(lengths) == n//2
    assert all(h*k <= 1 << h for h, k in Counter(lengths).items())
    return sorted(lengths)


def characters(n, hist, signatures, lengths):
    m = n//2
    target = (1 << m)-1
    by_sum = {s: transform(row) for s, row in hist.items()}
    ranks, biases = [], []
    images, distances = {}, []
    polys = krawtchouk(n)
    for mask in range(1 << m):
        # Polarize the raw phase on pairs of coordinate vectors.
        matrix = []
        for i in range(n):
            row = 0
            for j in range(n):
                change = signatures[(1 << i) ^ (1 << j)] ^ signatures[1 << i] ^ signatures[1 << j]
                value = (mask & change).bit_count() % 2
                lag = min(abs(i-j), n-abs(i-j))
                assert value == (0 if lag == 0 else (mask >> (lag-1)) & 1)
                row |= value << j
            matrix.append(row)
        basis = row_reduce(matrix, n)
        r = len(basis)
        if basis not in images:
            images[basis], distance = check_code(basis, n)
            distances.append((r, distance))
        ranks.append(r)
        total = sum(v[mask] for v in by_sum.values())
        assert r % 2 == 0 and abs(total) == 1 << (n-r//2)
        biases.append(total)
        for s, spectrum in by_sum.items():
            w = (n-s)//2
            w = n-w if w % 2 else w
            assert spectrum[mask ^ target] == (-1)**(w//2)*spectrum[mask]
        if n <= 13:
            spectrum = transform((-1)**((mask & x).bit_count()) for x in signatures)
            assert spectrum[0] == total
            assert {j for j, v in enumerate(spectrum) if v} == images[basis]
            assert all(abs(spectrum[j]) == abs(total) for j in images[basis])
            weights = Counter()
            for j in images[basis]:
                weights[j.bit_count()] += spectrum[j]
            for s, values in by_sum.items():
                rebuilt = sum(v*polys[j][(n-s)//2] for j, v in weights.items())
                assert rebuilt == values[mask] << n
    assert all(r+ranks[i ^ target] >= n-1 for i, r in enumerate(ranks))
    expected = Counter({0: 1})
    for h in lengths:
        expected += Counter({r+2*h: v*((1 << h)-1) for r, v in expected.items()})
    assert Counter(ranks) == expected
    assert Fraction(sum(t*t for t in biases), 1 << (2*n)) == prod(
        1+Fraction(1, 1 << h)-Fraction(1, 1 << (2*h)) for h in lengths)
    assert Fraction(sum(abs(t)**3 for t in biases), 1 << (3*n)) <= 2
    report = dict(ranks=dict(sorted(expected.items())), rank_and_extended_distance=sorted(distances),
                  extended_words=sum(1 << (r+1) for r, _ in distances),
                  information_set_translates=n*len(images),
                  phase_supports_checked=len(ranks) if n <= 13 else 0)
    return by_sum, report, ranks


def paired_check(n, hist, by_sum, ranks, free_pairs):
    """Compare the representative transform on every compatible target with pair counts."""
    q = len(ranks)
    u = q-1
    keep = [(r, i) < (ranks[i ^ u], i ^ u) for i, r in enumerate(ranks)]
    assert sum(keep) == q//2
    free = [sum(row[i] for row in by_sum.values()) for i in range(q)]
    assert transform([v*v for v in free]) == [q*free_pairs[i] for i in range(q)]
    checks = pairs = 0
    for a, b in combinations_with_replacement(range(1, isqrt(4*n)+1, 2), 2):
        if a*a+b*b > 4*n:
            continue
        raw = [0]*q
        for i, x in enumerate(hist[a]):
            if x:
                for j, y in enumerate(hist[b]):
                    raw[i ^ j] += x*y
        size = by_sum[a][0]*by_sum[b][0]
        assert sum(raw) == size
        coeff = [(by_sum[a][i]*by_sum[b][i]*keep[i] << (2*n)) - size*free[i]**2
                 for i in range(q)]
        h = transform(coeff)
        assert sum(x*x for x in h) == q*sum(x*x for x in coeff)
        parity = by_sum[a][u]*by_sum[b][u] < 0
        for z, v in enumerate(raw):
            if z.bit_count() % 2 == parity:
                assert h[z] == ((q//2)*v << (2*n))-q*size*free_pairs[z]
                checks += 1
            else:
                assert not v
        pairs += 1
    assert checks == pairs*q//2
    return dict(tail_weight_pairs=pairs, compatible_targets=checks)


def count(n):
    m, u = n//2, (1 << (n//2))-1
    hist, signatures = outputs(n)
    lengths = orbits(n)
    by_sum, report, ranks = characters(n, hist, signatures, lengths)
    sparse = {s: [(i, v) for i, v in enumerate(row) if v] for s, row in hist.items()}
    pairs = Counter()
    outputs_only = Counter()
    for s, t in product(hist, repeat=2):
        energy = s*s+t*t
        for i, x in sparse[s]:
            for j, y in sparse[t]:
                pairs[energy, i ^ j] += x*y
                outputs_only[i ^ j] += x*y
    assert sum(pairs.values()) == 1 << (2*n)
    joint = sum(v*pairs[4*n-e, i ^ u] for (e, i), v in pairs.items())
    hits = sum(v*outputs_only[i ^ u] for i, v in outputs_only.items())
    probability = prod(Fraction(1, 1 << h)*(1-Fraction(1, 1 << (4*h))) for h in lengths)
    assert Fraction(hits, 1 << (4*n)) == probability
    report.update(paired_check(n, hist, by_sum, ranks, outputs_only))

    shell = classes = by_character = 0
    distinct = {}
    for sums in product(hist, repeat=4):
        if sum(s*s for s in sums) != 4*n:
            continue
        classes += 1
        key = tuple(sorted(abs(s) for s in sums))
        if key not in distinct:
            terms = [(-1)**i.bit_count()*prod(by_sum[s][i] for s in key) for i in range(1 << m)]
            assert all(v == terms[i ^ u] for i, v in enumerate(terms))
            count, remainder = divmod(sum(terms), 1 << m)
            assert not remainder and 0 <= count <= terms[0]
            distinct[key] = terms[0], count
        size, subtotal = distinct[key]
        shell += size
        by_character += subtotal
    sigma = sum(d for d in range(1, n+1) if n % d == 0)
    assert classes == 16*sigma and by_character == joint
    return dict(n=n, sign_rows=1 << n, characters=1 << m, orbit_lengths=lengths, **report,
                sigma=sigma, signed_ordered_classes=classes, absolute_classes=len(distinct),
                row_sum_count=shell, mod8_count=hits, joint_count=joint,
                mod8_probability=str(probability), joint_over_independent=str(Fraction(joint, shell)/probability))


def layer_minimum(n):
    sizes = {s: comb(n, (n-s)//2) for s in range(1, isqrt(4*n)+1, 2)}
    triples = [s for s in combinations_with_replacement(sizes, 3) if sum(x*x for x in s) <= 4*n]
    smallest, witness = min((prod(sizes[x] for x in s), s) for s in triples)
    # Square before comparison to avoid approximating sqrt(n).
    ratio_squared = Fraction((64*smallest)**2*n**3, 1 << (6*n))
    assert ratio_squared >= 1
    return dict(n=n, absolute_unordered_triples=len(triples), minimum_at=witness,
                squared_ratio_floor_thousandths=(1000*ratio_squared)//1)


def distance_check():
    # Bound exp(4) by a finite series and a geometric majorant for the tail.
    exp_upper = sum(Fraction(4**i, factorial(i)) for i in range(13))
    exp_upper += Fraction(4**13, factorial(13))/(1-Fraction(4, 14))
    assert exp_upper < 55
    cases = []
    for r, eta in enumerate((Fraction(1, 2500), Fraction(1, 400), Fraction(9, 1000)), 1):
        a, b = [sum(comb(r-1, j)*4**(r-1-j)*factorial(j+offset) for j in range(r))
                for offset in (2, 3)]
        lower = Fraction(a*a, 220*factorial(r-1)*(16*a+2*b))
        assert lower > eta
        cases.append(dict(r=r, a=a, b=b, mu_over_four_lower=str(lower), eta=str(eta)))
    return dict(exp_four_upper=str(exp_upper), cases=cases)


def error_check():
    assert 6*863 > Fraction(143, 2)**2
    assert (Fraction(863, 2)-32)*6/32 > 65
    assert 121 < 4*2**5 and 863 > 60*14
    total = Fraction(4*4*64*863*30*40, 1 << 60)
    assert total == Fraction(64725, 1 << 46) < Fraction(1, 10**9)
    relative = total/Fraction(3, 8)
    missing = relative/2
    assert relative < Fraction(3, 10**9) and missing < Fraction(1, 750000000)
    values = []
    for n in range(863, 964, 2):
        moment = prod(1+Fraction(1, 1 << h)-Fraction(1, 1 << (2*h)) for h in orbits(n))
        assert moment <= 4*(n.bit_length()-1)
        values.append((moment, n))
    maximum, argmax = max(values)
    return dict(total=str(total), strict_upper="1/1000000000", relative=str(relative),
                mean_two_rows=str(total/2), no_completion=str(missing),
                orbit_check=dict(first=863, last=963, odd_lengths=len(values),
                                 maximum_at=argmax, maximum=str(maximum)),
                layer_checks=[layer_minimum(n) for n in (863, 865, 867)])


def solve():
    cases = [count(n) for n in range(3, 18, 2)]
    exception = counterexample()
    powers = [five_power(k) for k in (0, 1)]
    bounds = error_check()
    source = Path(__file__)
    # Only now compare the independently reconstructed counts with the other record.
    previous = source.with_name("joint_863.json").read_bytes()
    small = {row["n"]: row for row in json.loads(previous)["small_checks"]}
    matched = []
    for row in cases:
        n = row["n"]
        if n in small:
            assert row["joint_count"] == small[n]["joint_count"]
            assert row["absolute_classes"] == small[n]["representative_count"]
            matched.append(n)
    assert matched == [3, 5, 7, 11, 13]
    return dict(command="python -B -X utf8 hadamard/checks/odd_shells.py",
                source_sha256=sha256(source.read_bytes()).hexdigest(),
                joint_863_sha256=sha256(previous).hexdigest(), matched=matched,
                counterexample=exception, five_powers=powers, bounds=bounds,
                distance=distance_check(), cases=cases)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    result = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
    for case in result["cases"]:
        print(case["n"], case["signed_ordered_classes"], case["joint_count"])
