"""Independent integer witnesses for the spectral estimates in lift-blocks.md."""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path


def require_digest(path):
    data = path.read_bytes()
    block = json.loads(data)
    assert sha256(path.with_suffix(".py").read_bytes()).hexdigest() == block["source_sha256"]
    return block, sha256(data).hexdigest()


def signs(row):
    return "".join("+" if x > 0 else "-" for x in row)


def compress(row, d):
    bins = [0]*d
    for i, x in enumerate(row):
        bins[i % d] += x
    return tuple(bins)


def correlation(row):
    n = len(row)
    mask = int(signs(row).replace("+", "1").replace("-", "0"), 2)
    return tuple(n-2*(mask ^ (((mask << j) | (mask >> (n-j))) & ((1 << n)-1))).bit_count()
                 for j in range(n))


def gram_minors(x, y):
    r = [a+b for a, b in zip(correlation(x), correlation(y), strict=True)]
    matrix = [[59*(i == j)-r[(i-j) % 15] for j in range(15)] for i in range(15)]
    minors = []
    previous = 1
    for k in range(15):
        pivot = matrix[k][k]
        assert pivot > 0
        minors.append(pivot)
        for i in range(k+1, 15):
            for j in range(k+1, 15):
                value = pivot*matrix[i][j]-matrix[i][k]*matrix[k][j]
                matrix[i][j], remainder = divmod(value, previous)
                assert not remainder
        previous = pivot
    return dict(x=signs(x), y=signs(y), minors=minors)


def block_options(data, base):
    # Recover the entire families from the 3 by 5 table certificate and the
    # signed dihedral maps, without importing either generating program.
    output = []
    for j, column in enumerate(data["columns"]):
        group = []
        for i, (name, sign, direction, shift) in enumerate(column["signed_dihedral_maps"]):
            rows = []
            for record in base["fibres"][name]["rows"]:
                row = tuple(1 if x == "+" else -1 for x in record["signs"])
                value = tuple(sign*row[(direction*t+shift) % 15] for t in range(15))
                assert all(compress(value, d) == tuple(data["templates_by_column"][str(d)][j][i])
                           for d in (3, 5))
                rows.append(value)
            assert len(set(rows)) == column["choices"][i]
            group.append(sorted(rows))
        output.append(group)
    for d in (3, 5):
        for i, j in product(range(4), repeat=2):
            expanded = Counter()
            for r in range(4):
                x, y = output[i][r][0], output[j][r][0]
                for p, a in enumerate(x):
                    for q, b in enumerate(y):
                        expanded[(q-p) % d] += a*b
            assert all(expanded[t] == 60*(i == j and t == 0) for t in range(d))
    return output


def trace_bound(row):
    n = len(row)
    # The power sum of the Fourier powers is n times the constant coefficient.
    values = correlation(row)
    for _ in range(7):
        values = [sum(v*values[(t-i) % n] for i, v in enumerate(values)) for t in range(n)]
    assert n*values[0] < (4*n)**128
    return n*values[0]


def finite(data, options, changes):
    labels = data["signed_column_labels"]
    length = len(labels)
    n = 15*length
    rows = []
    for i, (t0, index) in enumerate(changes):
        row = [0]*n
        for t, label in enumerate(labels):
            block = options[abs(label)-1][i][index if t == t0 else 0]
            row[t::length] = [a if label > 0 else -a for a in block]
        rows.append(row)
    powers = [trace_bound(x) for x in rows]
    total = list(map(sum, zip(*(correlation(x) for x in rows), strict=True)))
    assert (total[length]-total[7*length]) % 8 == 4
    divisors = [d for d in range(1, n) if n % d == 0]
    for d in divisors:
        assert compress(total, d) == (4*n,)+(0,)*(d-1)
    return dict(n=n, rows=list(map(signs, rows)), changes=changes, divisors=divisors,
                traces=powers, trace_threshold=(4*n)**128, gap=total[length]-total[7*length])


def solve():
    here = Path(__file__)
    data, h1 = require_digest(here.with_name("lift_blocks.json"))
    base, h2 = require_digest(here.with_name("quotient_gap.json"))
    opts = block_options(data, base)
    pairs = [gram_minors(opts[0][i][0], opts[1][i][0]) for i in range(4)]
    changes = [[(0, 5), (0, 2), (0, 1), (2, 11)],
               [(0, 3), (2, 1), (0, 0), (0, 0)],
               [(8, 1), (2, 1), (0, 0), (1, 1)]]
    examples = [finite(example, opts, updates)
                for example, updates in zip(data["examples"][:3], changes, strict=True)]
    assert 4*59*60 < 2**14
    assert 15*(2+640*8)*32 < 2**22 and 52 < 8**2
    return dict(source_sha256=sha256(here.read_bytes()).hexdigest(),
                lift_blocks_sha256=h1, quotient_gap_sha256=h2,
                pair_threshold=59, block_pairs=pairs, trace_exponent=128, examples=examples)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    result = solve()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf8")
    print([min(p["minors"]) for p in result["block_pairs"]])
    print([(c["n"], len(c["traces"]), c["gap"] % 8) for c in result["examples"]])
