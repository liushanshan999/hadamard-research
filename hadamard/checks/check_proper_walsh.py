"""Independent finite checks for primitive binary autocorrelation characters.

Only Python integers are used. Bit j of a word indicates a negative entry at j.
"""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, product
from math import comb, gcd, prod
from pathlib import Path
import json


def digest(values):
    return sha256(json.dumps(values, separators=(",", ":")).encode()).hexdigest()


def basis(words):
    pivots = {}
    for word in words:
        while word:
            h = word.bit_length()
            if h not in pivots:
                pivots[h] = word
                break
            word ^= pivots[h]
    return list(pivots.values())


def span(words):
    values = [0]
    for x in words:
        values.extend([v ^ x for v in values])
    return values


def walsh(values):
    out = list(values)
    h = 1
    while h < len(out):
        for top in range(h, len(out), 2*h):
            for j in range(top, top+h):
                x, y = out[j-h], out[j]
                out[j-h], out[j] = x+y, x-y
        h *= 2
    assert h == len(out)
    return out


def dot(x, y):
    return (x & y).bit_count() % 2


def rotate(x, k, n):
    return ((x << k) & ((1 << n)-1)) | (x >> (n-k))


def overlap(x, n):
    return sum(dot(x, rotate(x, k, n)) << (k-1) for k in range(1, n//2+1))


def expand(x, n):
    return sum(((1 << k) | (1 << (n-k))) for k in range(1, n//2+1)
               if x & (1 << (k-1)))


def linear_table(columns):
    # Chunked binary linear map, independent of any finite field factorization.
    tables = [span(columns[j:j+8]) for j in range(0, len(columns), 8)]

    def apply(x):
        y = 0
        for table in tables:
            y ^= table[x & 255]
            x >>= 8
        assert x == 0
        return y
    return apply


def turyn(n):
    q = 2*n-1
    assert all(q % j for j in range(2, q))
    squares = {x*x % q for x in range(1, q)}
    d = next(j for j in range(1, q) if j not in squares)
    for x in range(q):
        for y in range(q):
            if (x*x-d*y*y) % q != 1:
                continue
            a, b = 1, 0
            orbit = []
            while True:
                orbit.append((a, b))
                a, b = (a*x+d*b*y) % q, (b*x+a*y) % q
                if (a, b) == (1, 0):
                    break
            if len(orbit) != n:
                continue
            front = sum(1 << j for j, (a, _) in enumerate(orbit) if a not in squares)
            tail = sum(1 << j for j, (_, b) in enumerate(orbit) if j and b not in squares)
            rows = [front, front, tail, tail ^ ((1 << n)-2)]
            assert all(r.bit_count() % 2 == 0 for r in rows)
            for k in range(n):
                assert sum(n-2*(r ^ rotate(r, k, n)).bit_count()
                           for r in rows) == 4*n*(k == 0)
            return rows, dict(q=q, D=d, generator=[x, y], masks=[hex(r) for r in rows])
    raise AssertionError("no norm-one generator")


class Check:
    def __init__(self, n):
        self.n, self.m = n, n//2
        self.full = (1 << n)-1
        self.proper = [d for d in range(1, n) if n % d == 0]
        self.primes = [d for d in range(3, n+1) if n % d == 0 and
                       all(d % j for j in range(2, d))]
        self.phi = sum(gcd(i, n) == 1 for i in range(n))
        self.h = next(h for h in range(1, n) if pow(2, h, n) in (1, n-1))
        self.H = self.phi//(2*self.h)
        assert 2*self.h*self.H == self.phi
        self.classes = {d: [sum(1 << i for i in range(j, n, d)) for j in range(d)]
                        for d in self.proper}
        self.weights = [bits for d, blocks in self.classes.items() if prod(self.primes) % (n//d) == 0
                        for bits in blocks]
        p = 1
        for bits in self.weights:
            if bits & 1:
                p ^= bits
        self.p = p
        self.half = lambda u: (u >> 1) & ((1 << self.m)-1)
        self.project = linear_table([rotate(p, j, n) for j in range(n)])
        self.image = basis(rotate(p, j, n) for j in range(n))
        assert p == expand(self.half(p), n) and self.project(p) == p
        assert len(self.image) == self.phi
        assert not any(self.project(y) for v in self.classes.values() for y in v)
        shifts = [expand(1 << j, n) for j in range(self.m)]
        projected = [self.project(y) for y in shifts]
        assert all(y == expand(self.half(y), n) for y in projected)
        assert all(dot(x, 1 << j) == dot(y, 1 << i)
                   for i, x in enumerate(map(self.half, projected))
                   for j, y in enumerate(map(self.half, projected)))
        self.B = basis(map(self.half, projected))
        assert len(self.B) == self.phi//2
        self.encode = linear_table([sum(dot(b, 1 << j) << k for k, b in enumerate(self.B))
                                    for j in range(self.m)])
        assert len(basis(map(self.encode, self.B))) == len(self.B)
        self.R = span(self.B)
        self.partner = self.R.index(self.half(p))
        self.ranks = []
        self.cuts = []
        self.rank_report = self._rank_checks()

    def _rank_checks(self):
        n, m = self.n, self.m
        for z in self.R:
            r = expand(z, n)
            assert self.project(r) == r
            rows = [rotate(r, j, n) for j in range(n)]
            rank = len(basis(rows))
            self.ranks.append(rank)
            # A prefix-vs-complement cut gives an explicit disjoint minor.
            k = len(basis(row >> m for row in rows[:m]))
            self.cuts.append(k)
        q = 1 << self.h
        expected = Counter()
        extra_cuts = []
        for i, rank in enumerate(self.ranks):
            assert rank % (2*self.h) == 0 and self.ranks[i ^ self.partner] % (2*self.h) == 0
            pair_rank = min(rank, self.ranks[i ^ self.partner])
            # A prefix need not witness the maximum disjoint rank. Try
            # decimated prefixes and record the actual row/column split.
            if 6*self.cuts[i] < pair_rank:
                r = expand(self.R[i], n)
                rows = [rotate(r, j, n) for j in range(n)]
                candidates = []
                for u in range(2, n):
                    if gcd(u, n) != 1:
                        continue
                    mask = sum(1 << j for j in range(n) if u*j % n >= m)
                    k = len(basis(rows[j] & mask for j in range(n) if u*j % n < m))
                    candidates.append((k, u, mask))
                k, u, mask = max(candidates)
                extra_cuts.append(dict(kernel=hex(r), pair_rank=pair_rank,
                                       prefix_rank=self.cuts[i], multiplier=u,
                                       column_mask=hex(mask), rank=k))
                self.cuts[i] = k
            assert 6*self.cuts[i] >= pair_rank
            expected[pair_rank] += 1
        assert Counter(self.ranks) == {2*self.h*j: comb(self.H, j)*(q-1)**j
                                       for j in range(self.H+1)}
        # Rank zero on either side occurs precisely for 0 and the projector.
        assert expected[0] == 2
        for k, value in expected.items():
            if k:
                j = k//(2*self.h)
                assert value <= 2*comb(self.H, j)*(q-1)**j
        return dict(characters=len(self.R), ranks=dict(sorted(Counter(self.ranks).items())),
                    minimum_pair_ranks=dict(sorted(expected.items())),
                    cut_ranks=dict(sorted(Counter(self.cuts).items())), extra_cuts=extra_cuts,
                    rank_and_cut_sha256=digest([self.ranks, self.cuts]))

    def q_p(self, a):
        return sum(comb((a & s).bit_count(), 2) for s in self.weights) % 2

    def collision(self):
        n = self.n
        counts = [0]*len(self.R)
        # For larger n use the primitive ideal, a quotient of the full cube.
        small = n <= 17
        words = range(1 << n) if small else span(self.image)
        if small:
            real, imag = [0]*len(self.R), [0]*len(self.R)
            masks = [sum(1 << j for j in range(n) if (3*j+1) % 4 == u) for u in range(4)]
        for a in words:
            raw = overlap(a, n)
            idx = self.encode(raw)
            assert dot(raw, self.half(self.p)) == self.q_p(a)
            if small:
                phase = sum(u*(a & b).bit_count() for u, b in enumerate(masks)) % 4
                (real if phase % 2 == 0 else imag)[idx] += 1 if phase < 2 else -1
                if a.bit_count() % 2:
                    continue
                assert self.project(expand(raw, n)) == expand(overlap(self.project(a), n), n)
            counts[idx] += 1
        total = sum(counts)
        q = 1 << self.h
        coll = sum(v*v for v in counts)
        assert total == 1 << (n-1 if small else self.phi)
        assert coll*q**(4*self.H) == total**2*(q**3+q**2-q)**self.H
        spectrum = walsh(counts)
        assert all(v*v*(1 << r) == total**2 for v, r in zip(spectrum, self.ranks, strict=True))
        assert sum(v*v for v in spectrum) == coll*len(self.R)
        if small:
            for x, y, k in zip(walsh(real), walsh(imag), self.cuts, strict=True):
                assert (x*x+y*y)*(1 << k) <= 1 << (2*n)
        return dict(space="even" if small else "primitive", words=total,
                    qp_checks=len(words), collision_pairs=coll,
                    field_phases=len(self.R) if small else 0, spectrum_sha256=digest(spectrum))

    def fibre(self, word):
        p = self.primes[0]
        lines = self.classes[self.n//p]
        others = [x for d in self.primes[1:] for x in self.classes[self.n//d]]
        choices = []
        for line in lines:
            positions = [1 << j for j in range(self.n) if line >> j & 1]
            choices.append([sum(g) for g in combinations(positions, (word & line).bit_count())])
        # Match the two halves on all remaining maximal proper quotient coordinates.
        mid = len(choices)//2
        right = defaultdict(list)
        for terms in product(*choices[mid:]):
            a = sum(terms)
            right[tuple((a & s).bit_count() for s in others)].append(a)
        for terms in product(*choices[:mid]):
            a = sum(terms)
            target = tuple((word & s).bit_count()-(a & s).bit_count() for s in others)
            for b in right.get(target, []):
                yield a | b

    def boxes(self, word):
        corners = [(sum(self.n//p for p, bit in zip(self.primes, v) if bit) % self.n,
                    sum(v) % 2) for v in product((0, 1), repeat=len(self.primes))]
        mask = sum(1 << j for j, _ in corners)
        odd = sum(1 << j for j, v in corners if v)
        assert mask.bit_count() == 1 << len(self.primes)
        assert self.project(mask) == mask
        boxes = [rotate(mask, j, self.n) for j in range(self.n)]
        assert len(basis(boxes)) == self.phi
        available, chosen, used = [], [], 0
        for j, block in enumerate(boxes):
            pattern = rotate(odd, j, self.n)
            if word & block not in (pattern, pattern ^ block):
                continue
            available.append(j)
            if not used & block:
                chosen.append(j)
                used |= block
        flips = span([boxes[j] for j in chosen])
        margins = [u for b in self.classes.values() for u in b]
        for x in flips:
            assert all(((x ^ word) & u).bit_count() == (word & u).bit_count() for u in margins)
        # The polar matrix on the span of legal toggles controls its signed sum.
        patterns = [overlap(word ^ x, self.n) for x in flips]
        signatures = []
        for i in range(0, len(self.R), max(1, len(self.R)//128)):
            z = self.R[i]
            kernel = expand(z, self.n)
            vectors = [sum(dot(boxes[j], rotate(kernel, u, self.n)) << u
                           for u in range(self.n)) for j in chosen]
            projected_rank = len(basis(vectors))
            restricted = len(basis(sum(dot(v, boxes[j]) << t for t, j in enumerate(chosen))
                                   for v in vectors))
            assert restricted >= 2*projected_rank-self.ranks[i]
            score = sum((-1)**dot(z, x) for x in patterns)
            assert score == 0 or score**2*(1 << restricted) == len(flips)**2
            signatures.append((projected_rank, restricted, abs(score)))
        return dict(alternating=available, disjoint=chosen, flip_subsets=len(flips),
                    character_tests=len(signatures), max_rank=max(r for _, r, _ in signatures),
                    restrictions_sha256=digest(signatures))

    def fibre_spectrum(self, word):
        hist = Counter()
        margins = [s for blocks in self.classes.values() for s in blocks]
        target = [(word & s).bit_count() for s in margins]
        count = 0
        for a in self.fibre(word):
            assert [(a & s).bit_count() for s in margins] == target
            assert self.project(a ^ word) == a ^ word
            raw = overlap(a, self.n)
            hist[raw] += 1
            count += 1
        assert hist[overlap(word, self.n)] and count
        bins = [0]*len(self.R)
        for x, v in hist.items():
            bins[self.encode(x)] += v
        assert sum(v != 0 for v in bins) == len(hist)
        spec = walsh(bins)
        sign = (-1)**self.q_p(word)
        assert all(spec[i ^ self.partner] == sign*v for i, v in enumerate(spec))
        assert sum(v*v for v in spec) == len(self.R)*sum(v*v for v in hist.values())
        for i in range(0, len(spec), max(1, len(spec)//16)):
            assert spec[i] == sum(v*(-1)**dot(x, self.R[i]) for x, v in hist.items())
        return hist, spec, dict(cardinality=count, qp=self.q_p(word), outputs=len(hist),
                               spectrum_sha256=digest(spec), boxes=self.boxes(word))

    def hits(self):
        words, meta = turyn(self.n)
        A, C, D = (self.fibre_spectrum(words[j]) for j in (0, 2, 3))
        target = (1 << self.m)-1
        u = self.encode(target)
        terms = [a*a*c*d*(-1)**dot(i, u) for i, (a, c, d) in
                 enumerate(zip(A[1], C[1], D[1], strict=True))]
        total = prod(r[2]["cardinality"] for r in [A, A, C, D])
        assert terms[0] == terms[self.partner] == total
        hits, remainder = divmod(sum(terms), len(self.R))
        assert 0 < hits <= total and not remainder
        # Independent test in raw lag coordinates, with no projection or character basis.
        if self.n <= 27:
            left = Counter()
            for x, v in A[0].items():
                for y, w in A[0].items():
                    left[x ^ y] += v*w
            direct = sum(v*w*left[x ^ y ^ target] for x, v in C[0].items()
                         for y, w in D[0].items())
            assert hits == direct
            method = "raw_lag_pair_enumeration"
        else:
            differences = basis(x ^ next(iter(b)) for b in (A[0], C[0], D[0]) for x in b)
            pivot_bits = [x.bit_length()-1 for x in differences]
            compress = linear_table([1 << pivot_bits.index(j) if j in pivot_bits else 0
                                     for j in range(self.m)])
            assert len(basis(map(compress, differences))) == len(pivot_bits)
            raw_spectra = []
            for hist in (A[0], C[0], D[0]):
                bins = [0]*(1 << len(pivot_bits))
                for x, v in hist.items():
                    bins[compress(x)] += v
                raw_spectra.append(walsh(bins))
            raw = sum(a*a*c*d*(-1)**dot(i, compress(target)) for i, (a, c, d)
                      in enumerate(zip(*raw_spectra, strict=True)))
            assert raw == hits*(1 << len(pivot_bits))
            method = "independent_raw_lag_basis"
        return dict(reference=meta, A=A[2], C=C[2], D=D[2], total=total, hits=hits,
                    secondary_method=method, correction_numerator=sum(terms)-2*total)


def run():
    cases = []
    for n in (*range(3, 18, 2), 21, 27, 33, 45, 51):
        test = Check(n)
        result = dict(n=n, h=test.h, H=test.H, projector=hex(test.p), ranks=test.rank_report)
        if n <= 33:
            result["collision"] = test.collision()
        if n in (3, 7, 9, 15, 21, 27, 45, 51):
            result["fibres"] = test.hits()
        cases.append(result)
    return dict(source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(), cases=cases)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    report = run()
    Path(__file__).with_suffix(".json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf8")
    for case in report["cases"]:
        info = case.get("fibres", {})
        print(case["n"], case["ranks"]["characters"], info.get("hits"), info.get("total"))
