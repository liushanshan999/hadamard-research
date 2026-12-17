"""Verify complete, disjoint C6-reflection batches against the projection table."""
import argparse
import json
from pathlib import Path

from run_batch143 import costs, digest, patterns, root


names = ('batch143.cpp', 'lift143.cpp', 'six143.cpp', 'six143.json',
         'coupled143.py', 'run_batch143.py')
metrics = ('matches', 'compatible', 'representatives', 'groups', 'phase_choices',
           'pair_budget', 'fingerprint_hits', 'full')


def load(path):
    return json.loads(path.read_text(encoding='utf8'))


def verify(paths):
    assert __debug__
    sources = {n: digest(root/n) for n in names}
    projection = load(root/'six143.json')['cases']
    reference = list(patterns(pure=True))
    assert len(reference) == len(projection) == 60
    expected = {c['index']: c for c in projection}
    assert sorted(expected) == list(range(60))
    for i, order in enumerate(reference):
        assert tuple(map(tuple, expected[i]['order'])) == order
        assert 73 - sum(min(costs(v, True)) for v in order) == expected[i]['spare']
    done = {}
    for path in paths:
        batch = load(path)
        assert batch['sources'] == sources, path
        for row in batch['cases']:
            assert set(row) == {'index', 'spare', *metrics}
            assert all(type(v) is int and v >= 0 for v in row.values())
            i = row['index']
            assert i not in done, (path, i)
            assert all(row[k] == expected[i][k] for k in ('matches', 'compatible', 'spare'))
            assert 0 < row['representatives'] <= row['compatible'] <= row['matches']
            assert 0 < row['representatives'] <= row['groups'] <= row['phase_choices']
            assert 2*row['groups'] <= row['pair_budget']
            assert row['fingerprint_hits'] == row['full'] == 0
            done[i] = row
    assert set(done) == {i for i, row in expected.items() if row['compatible']}
    assert len(done) == 49 and sum(c['compatible'] for c in done.values()) == 295480
    rows = [done[i] for i in sorted(done)]
    summary = []
    for s in sorted({c['spare'] for c in projection}):
        raw = [c for c in projection if c['spare'] == s]
        selected = [c for c in rows if c['spare'] == s]
        sums = {k: sum(c[k] for c in selected) for k in metrics[1:]}
        summary.append(dict(spare=s, profiles=len(raw), tested=len(selected),
                            matches=sum(c['matches'] for c in raw), **sums))
    totals = {k: sum(r[k] for r in summary) for k in summary[0] if k != 'spare'}
    return dict(sources=sources, cases=rows, by_spare=summary, totals=totals)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('batches', nargs='*', type=Path)
    args = parser.parse_args()
    output = root/'batch143.json'
    result = verify(args.batches or [output])
    if args.batches:
        output.write_text(json.dumps(result, indent=2)+'\n', encoding='utf8')
    elif 'totals' in load(output):
        assert load(output) == result
    for row in result['by_spare']:
        print(row)
    print(result['totals'])
