"""Run one C6-reflection profile per process, retaining verified checkpoints."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
from pathlib import Path
import argparse
import json
import subprocess
import time

from coupled143 import costs, patterns


root = Path(__file__).resolve().parent


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def evaluate(exe, case):
    rows = sorted({tuple(r) for r in case['order']})
    budgets = {r: min(costs(r, True)) + case['spare'] for r in rows}
    spec = [r[:4] + (budgets[r],) for r in rows]
    spec.append(tuple(rows.index(tuple(r)) for r in case['order']) + (-1,))
    args = ''.join(' '.join(map(str, line)) + '\n' for line in spec)
    proc = subprocess.run([exe], input=args, stdout=subprocess.PIPE,
                          encoding='utf8', check=True)
    lines = proc.stdout.splitlines()
    assert len(lines) == len(rows) + 1
    for r, line in zip(rows, lines):
        n, m, *table = map(int, line.split())
        assert n == sum(v for k, v in costs(r, True).items() if k <= budgets[r])
        assert sum(table[1::2]) <= m <= n
    tag, *raw = lines[-1].split()
    assert tag == 'L' and len(raw) == 8
    names = ('matches', 'compatible', 'representatives', 'groups',
             'phase_choices', 'pair_budget', 'fingerprint_hits', 'full')
    result = dict(zip(names, map(int, raw)))
    assert all(result[k] == case[k] for k in ('matches', 'compatible'))
    assert result['representatives'] <= case['compatible']
    assert result['fingerprint_hits'] <= result['groups'] <= result['phase_choices']
    return dict(index=case['index'], spare=case['spare'], **result)


def run():
    parser = argparse.ArgumentParser()
    parser.add_argument('exe', type=Path)
    parser.add_argument('--workers', type=int, default=4)
    parser.add_argument('--output', type=Path, default=root / 'batch143.json')
    parser.add_argument('--indices', type=int, nargs='+')
    args = parser.parse_args()
    assert __debug__ and 1 <= args.workers <= 8
    sources = {n: digest(root / n) for n in ('batch143.cpp', 'lift143.cpp',
               'six143.cpp', 'six143.json', 'coupled143.py', 'run_batch143.py')}
    cases = json.loads((root / 'six143.json').read_text())['cases']
    reference = list(patterns(pure=True))
    assert len(cases) == len(reference) == 60
    assert sorted(c['index'] for c in cases) == list(range(60))
    for case in cases:
        order = tuple(map(tuple, case['order']))
        assert order == reference[case['index']]
        assert case['spare'] == 73 - sum(min(costs(r, True)) for r in order)
    selected = [c for c in cases if c['compatible'] and
                (args.indices is None or c['index'] in args.indices)]
    completed = {}
    if args.output.exists():
        data = json.loads(args.output.read_text())
        assert data['sources'] == sources
        completed = {c['index']: c for c in data['cases']}
    todo = [c for c in selected if c['index'] not in completed]
    todo.sort(key=lambda c: -c['compatible'])
    start = time.monotonic()
    with ThreadPoolExecutor(args.workers) as pool:
        futures = [pool.submit(evaluate, args.exe.resolve(), c) for c in todo]
        for future in as_completed(futures):
            row = future.result()
            completed[row['index']] = row
            data = dict(sources=sources, cases=[completed[i] for i in sorted(completed)])
            checkpoint = args.output.with_suffix('.part')
            checkpoint.write_text(json.dumps(data, indent=2) + '\n', encoding='utf8')
            checkpoint.replace(args.output)
            print(round(time.monotonic() - start, 1), len(completed), row, flush=True)
    assert all(digest(root / n) == h for n, h in sources.items())
    print('Checked:', len(completed), 'hits:', sum(r['full'] for r in completed.values()))


if __name__ == '__main__':
    run()
