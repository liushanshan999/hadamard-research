"""Eight-point proof for time offsets (0,19,19,0), both sides and Walsh classes."""
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

import numpy as np

from core432 import functions, matrix, step
from direct27audit import apply, basis, inside, pack


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FS = functions()
BITS = ((1 - np.asarray(FS, dtype=np.int16)) // 2).reshape(4, 27, 16)
TIME = np.arange(27)
I = np.eye(27, dtype=np.int16)
J = I[-TIME]
FIXED = 1 | (1 << 27)
REPS = {1: 2, 3: 7, 5: 8}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def orbit_check():
    assert all(step(i ^ j) == step(i) ^ step(j) for i, j in product(range(16), repeat=2))
    assert np.array_equal(BITS, BITS[..., [step(x) for x in range(16)]])
    orbit = []
    for d in REPS:
        x = d
        for _ in range(5):
            orbit.append(x)
            x = step(x)
        assert x == d
    assert sorted(orbit) == list(range(1, 16))


def walsh(odd):
    h = np.array([[(-1)**(i & j).bit_count() for j in range(4)]
                  for i in range(4)], dtype=np.int16)
    h[0] *= 1 - 2*odd
    return h


def raw_blocks(a, b, c, d, bp, cp, dp, side):
    e = 1 - 2*side
    return np.array([[-a, b, c, d], [b, a, e*dp, -e*cp],
                     [c, -e*dp, a, e*bp], [d, e*cp, -e*bp, a]])


def blocks(delta, b, c, side):
    # Y=y-4, Z=z-4. Thus y+z+19=Y+Z and -y-z=19-Y-Z.
    u = TIME[:, None] + TIME
    i = np.arange(16)
    return raw_blocks(
        BITS[0, ((1-2*side)*(TIME[:, None]-TIME)) % 27],
        BITS[1, -u % 27][..., i ^ b], BITS[2, -u % 27][..., i ^ c],
        BITS[3, (19-u) % 27][..., i ^ b ^ c ^ delta],
        BITS[1, u % 27][..., i ^ b ^ delta], BITS[2, u % 27][..., i ^ c ^ delta],
        BITS[3, (19+u) % 27][..., i ^ b ^ c], side)


def check_signs():
    """Compare the seven-block formula with the actual core and all local bits."""
    data = b"".join(row.to_bytes(216, "little") for row in matrix(FS))
    core = 1-2*np.unpackbits(np.frombuffer(data, dtype=np.uint8),
                            bitorder="little").reshape(1728, 1728).astype(np.int16)
    bits = np.array(list(product(range(2), repeat=7)), dtype=np.int16).T
    for side in range(2):
        signs = raw_blocks(*([1]*7), side)
        for d, b, c in [(1, 0, 0), (3, 5, 14), (5, 13, 7)]:
            x = np.arange(1728)
            idx = (432*(x//432) + 16*((x//16 + 4 + np.repeat([0,19,19,0],432)) % 27)
                   + ((x % 16) ^ np.repeat([0,b,c,b ^ c ^ d],432)))
            src = (core if side else core.T)[np.ix_(idx, idx)]
            raw = blocks(d, b, c, side)
            k = signs[:, :, None, None, None] - 2*raw
            k = k[..., np.arange(16)[:, None] ^ np.arange(16)]
            assert np.array_equal(k.transpose(0,2,4,1,3,5).reshape(src.shape), src)
        raw = raw_blocks(*bits, side)
        for odd in range(2):
            h = walsh(odd)
            full = np.einsum("ia,ijx,jb->abx", h, signs[:, :, None]-2*raw, h)
            assert not (full % 4).any()
            g = -np.einsum("ikx,kj->ijx", raw, h)
            n = g[0, 0] & 1
            s, r = (g[1:3, 0] - g[0, 0]) & 1
            for i, j in product(range(4), repeat=2):
                want = n ^ odd ^ (((i ^ j) & 1)*r) ^ (((i ^ j) >> 1)*s)
                assert np.array_equal((full[i, j]//4) & 1, want)
                assert not ((g[i, j] - g[i, 0]) & 1).any()


def hyperplanes(d):
    h = np.array([(REPS[d] & x).bit_count() % 2 for x in range(16)])
    halves = np.array([np.flatnonzero(h == i) for i in range(2)])
    reps = np.array([[x for x in row if x < (x ^ d)] for row in halves])
    assert h[d] == 0 and reps.shape == (2,4)
    for x in range(16):
        for i in range(2):
            section = set(reps[i] ^ x)
            target = set(reps[i ^ h[x]])
            assert section == target or section == {v ^ d for v in target}
    return h, halves, reps


def compress(raw, d, odd, part):
    h, halves, reps = part
    w = walsh(odd)
    # G is used modulo blockwise constants. Check all double differences on H.
    sums = raw[..., halves].sum(axis=-1, dtype=np.int16)
    sg = -np.einsum("ikyzx,kj->ijyzx", sums, w)
    n = sg[0,0] & 1
    double = sg[1:3] - sg[1:3,:1] - sg[:1] + sg[0,0]
    for i, j in product(range(2), range(4)):
        assert np.array_equal(double[i,j] % 4, (2*((j >> i) & 1))*n)
    diff_sum = sg[1:3,0] - sg[0,0]
    assert not (diff_sum & 1).any()
    half = ((diff_sum//2) & 1) ^ (odd*n)
    diff = np.einsum("ikyzx,k->iyzx", raw[:1] - raw[1:3], w[:,0])
    slopes = (diff ^ diff[..., np.arange(16) ^ d]) & 1
    x = slopes[..., halves[:,0]]
    assert np.array_equal(slopes, x[..., h])
    y = diff[..., reps].sum(axis=-1, dtype=np.int16) & 1
    # The change of basis R,S -> R,R+S leaves the determinant unchanged.
    return np.stack([n, x[1], y[1], x[0] ^ x[1], y[0] ^ y[1], *half])


def all_types():
    cases = {}
    for d in REPS:
        part = hyperplanes(d)
        for b, c, side in product(range(16), range(16), range(2)):
            raw = blocks(d, b, c, side)
            for odd in range(2):
                f = compress(raw, d, odd, part)
                key = f.tobytes()
                if key not in cases:
                    cases[key] = (f, [])
                cases[key][1].append((d,b,c,side,odd))
    assert sum(len(items)*5 for f,items in cases.values()) == 3840*4
    return cases.values()


def enumerate_pairs(f, exe):
    first, second = f[...,0] ^ f[...,1], f[...,1]
    n, k, j, l, z = first
    assert np.array_equal(n,I) and np.array_equal(j,J) and not z.any()
    data = " ".join(str(pack(col)) for m in [j,k,l,*second] for col in m.T)
    run = subprocess.run([str(exe)], input=data, capture_output=True, check=True, text=True)
    tested, solved, visited, accepted = map(int, run.stderr.split())
    pairs = [int(c) | (int(g) << 27) for c,g in map(str.split, run.stdout.splitlines())]
    assert tested == 1 << 26 and len(pairs) == len(set(pairs)) == accepted
    return pairs, dict(evenG=tested, affineSystemsSolved=solved, pairsVisited=visited,
                       pairsAccepted=accepted, distinctG=len({x >> 27 for x in pairs}))


def equations(f):
    # Input is (c,g); the two output words are the values on the two halves.
    columns = []
    for op in f:
        a, b = op[...,0], op[...,1]
        columns.append([p | (q << 27) for left,right in [(a ^ b,a ^ b),(b,a)]
                        for p,q in zip(map(pack,left.T), map(pack,right.T))])

    def image(t):
        n,a,b,c,d,h,k = (apply(col,t) for col in columns)
        return n,a,b,a ^ c,b ^ d,h,k
    return image


def sieve(f, pairs):
    image = equations(f)
    table = {v: image(v) for v in pairs}
    assert all(0 <= v < 1 << 54 and not (v >> 27).bit_count() % 2
               and n == ((a & d) ^ (b & c))
               for v,(n,a,b,c,d,_,_) in table.items())
    trace = []
    while True:
        space = [image(x) for x,_ in basis(pairs)[0].values()]
        trace.append(dict(count=len(pairs), rank=len(space),
                          nonzeroG=sum(bool(t >> 27) for t in pairs),
                          nonzeroSlopes=sum(bool((table[t][1] | table[t][3]) & FIXED)
                                            for t in pairs)))
        kept = []
        for t in pairs:
            n,a,b,c,d,h,k = table[t]
            target = (h ^ d ^ (c & d)) | ((k ^ b ^ (a & b)) << 54)
            cols = []
            for m,p,q,r,s,_,_ in space:
                cols.append((m ^ (p & d) ^ (q & c)) | (((p & b) ^ (q & a)) << 54))
                cols.append(((r & d) ^ (s & c)) | ((m ^ (r & b) ^ (s & a)) << 54))
            if inside(basis(cols)[0], target):
                kept.append(t)
        if len(kept) == len(pairs):
            break
        pairs = kept
    assert 0 in pairs
    return trace, pairs


def main(exe):
    orbit_check()
    check_signs()
    cases = list(all_types())
    print("Compressed classes:",len(cases), flush=True)
    cache, records = {}, []
    for f, items in cases:
        key = f[:5].tobytes()
        if key not in cache:
            cache[key] = enumerate_pairs(f[:5], exe)
        pairs, stats = cache[key]
        trace, kept = sieve(f,pairs)
        print(items[0], [r["count"] for r in trace], trace[-1], flush=True)
        exceptional = [hex(t) for t in kept if t >> 27]
        records.append(dict(representative=items[0], multiplicity=5*len(items),
                            operatorsSHA256=sha256(f.tobytes()).hexdigest(),
                            initial=stats, rounds=trace, remainingNonzeroG=exceptional))
    assert len(cases) == 16 and len(cache) == 8
    assert all(r["rounds"][-1]["nonzeroSlopes"] == 0 for r in records)
    assert [r["count"] for r in records[0]["rounds"]] == [718,250,94,93]
    report = dict(command="python -B -X utf8 hadamard/checks/direct27half.py " +
                  (exe.relative_to(ROOT).as_posix() if exe.is_relative_to(ROOT) else str(exe)),
                  exitCode=0, timeOffsets=[0,19,19,0], binaryOffsetsWithNonzeroSum=3840,
                  sides=2, walshClasses=2, timeOrigin=4, projectionTypes=len(cases),
                  distinctEnumerations=len(cache), cases=records,
                  conclusion="Both delta slopes vanish at time 4; the opposite border repeats rows.",
                  sources={name:digest(HERE/name) for name in
                           ["direct27half.py","direct27half.cpp","core432.py",
                            "direct27audit.py","direct27cert.txt"]},
                  executableSHA256=digest(exe))
    Path(__file__).with_suffix(".json").write_text(json.dumps(report,indent=2)+"\n",
                                                  encoding="utf8")


if __name__ == "__main__":
    assert __debug__
    main(Path(sys.argv[1]).resolve() if len(sys.argv)>1 else ROOT/"tmp/direct27half.exe")
