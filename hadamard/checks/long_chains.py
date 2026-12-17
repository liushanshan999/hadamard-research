"""Long p-chains: compare all spectral signs with an independent binary inversion."""
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from random import Random

from chain_extrema import odd_shell, normalize
from reflection_pair import gram_check, invert, row
from twin_completion import divisors, layers, projection, turyn


def square(f):
    n = len(f)
    assert f[0] == 0 and f[1:] == f[:0:-1] and set(f[1:]) == {-1, 1}
    return [sum(v*f[(t-i) % n] for i, v in enumerate(f)) for t in range(n)]


def binary(w):
    # R_(delta+F)+R_(delta-F)=2 delta+2 W. Invert this target without knowing F.
    n = len(w)
    pairs, _ = invert([2*x for x in w[1:n//2+1]])
    good = set()
    for a, b in pairs:
        assert a ^ b == (1 << (n//2))-1
        f = [0]+row(a, n)[1:]
        if square(f) == w:
            good.add(normalize(f))
    return len(pairs), good


def spectral(f, p, a, q):
    n = p**a*q
    assert n == len(f)
    parts = {d: v for d, v in layers(f).items() if any(v)}
    ds = [q]+[d for d in parts if d != q]
    # Keep the order-q sign fixed; early rejection tests divisibility only.
    cols = list(zip(*(parts[d] for d in ds)))
    choices, roots = [], set()
    for rest in product((1, -1), repeat=len(ds)-1):
        signs = (1, *rest)
        vals = []
        for col in cols:
            z = sum(u*v for u, v in zip(col, signs))
            if z % n:
                break
            vals.append(z//n)
        else:
            assert vals[0] == 0 and all(abs(x) == 1 for x in vals[1:])
            choices.append(signs)
            roots.add(normalize(vals))
    groups = {}
    for d, pattern in zip(ds, zip(*choices)):
        groups.setdefault(pattern, []).append(d)
    colours = {d: k for k, group in enumerate(groups.values()) for d in group}
    assert len(choices) == len(roots) == 2**(len(groups)-1) <= 2**a
    assert all(len({colours[q], colours[p**j], colours[p**j*q]}) <= 2
               for j in range(1, a+1))
    blocks = []
    for i, group in enumerate(groups.values()):
        vals = [sum(parts[d][t] for d in group) for t in range(n)]
        assert all(z % n == 0 for z in vals)
        block = [z//n for z in vals]
        for t in range(1, n):
            j = next((j for j in range(1, a+1) if t % p**j), 0)
            tag = 0 if not j else colours[p**j]
            if j and t % q:
                tag = colours[p**j*q] if tag == 0 else (0 if tag == colours[p**j*q] else tag)
            assert block[t] == (f[t] if i == tag else 0)
        blocks.append(block)
    assert all(sum(abs(v) for v in col) == int(i != 0)
               for i, col in enumerate(zip(*blocks)))
    chains = [[d for d in ds if (d % q == 0) == bit and any(x % p**a for x in parts[d])]
              for bit in (False, True)]
    return roots, dict(trials=2**(len(ds)-1), active_chains=chains,
                       groups=list(groups.values()), count=len(roots))


def audit(p, a, q, kind):
    n = p**a*q
    extra = {}
    if kind == "classical":
        front, f, _, _ = turyn(2*n-1)
        extra = dict(front="".join("+" if i == 1 else "-" for i in front),
                     gram=gram_check([front, front, [1]+f[1:], [1]+[-v for v in f[1:]]]))
    elif kind == "maximum":
        f = [int(t % p**a == 0)-int(t % q == 0)
             +sum(odd_shell(t, p, i)*odd_shell(t, q, 1) for i in range(1, a+1))
             for t in range(n)]
    else:
        rng = Random(n)
        half = [rng.choice((-1, 1)) for _ in range(n//2)]
        f = [0]+half+half[::-1]
    w = square(f)
    roots, stats = spectral(f, p, a, q)
    mod16, recovered = binary(w)
    assert roots == recovered and normalize(f) in roots
    energies = {d: sum(w[::d]) for d in divisors(n)}
    assert all(sum(x*x for x in projection(f, d)) == e for d, e in energies.items())
    rejected = [d for d, e in energies.items() if e > 2*n-d-1]
    if not rejected:
        assert len(roots) <= 2**((2*a+1)//3)
    if kind == "classical":
        assert all(w[t]+sum(v*front[(t+i) % n] for i, v in enumerate(front))
                   == (2*n-1)*int(t == 0) for t in range(n))
        assert not rejected
    if kind == "maximum":
        assert len(roots) == 2**a and rejected
    return dict(p=p, a=a, q=q, n=n, kind=kind, mod16=mod16, **stats, **extra,
                energies=energies, rejected_divisors=rejected,
                reference="0"+"".join("+" if x == 1 else "-" for x in f[1:]))


def solve():
    files = ("long_chains.py", "chain_extrema.py", "twin_completion.py", "reflection_pair.py",
             "short_chains.py", "twin_glue.py", "colour_lift.py", "moment_orbits.py")
    cases = [audit(3, a, 5, kind) for a in (3, 4)
             for kind in ("maximum", "classical", "random")]
    assert any(max(map(len, c["active_chains"])) > 3 for c in cases)
    return dict(source_sha256={s: sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
                               for s in files}, cases=cases)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    data = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2)+"\n", encoding="utf8")
    for c in data["cases"]:
        print(c["n"], c["kind"], c["trials"], c["mod16"], c["count"],
              c["active_chains"], c.get("gram"))
