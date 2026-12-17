"""Verify the stored sixteen-point examples directly, without search imports."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import json


def verify(case):
    k, plane = case['size'], case['plane']
    words = case['f']
    assert len(words) == 4 and all(len(w) == 16*k and set(w) <= set('+-') for w in words)
    def add(a, b):
        if plane:
            return (a+b)%3 + 3*((a//3+b//3)%3)
        return (a+b)%k
    negatives = [{i for i,v in enumerate(w) if v == '-'} for w in words]
    for r, s in product(range(k), range(16)):
        pairs = sum((16*add(i//16,r) + ((i%16)^s)) in d for d in negatives for i in d)
        corr = 64*k-4*sum(map(len,negatives))+4*pairs
        assert corr == (4 if s else -60 if r else 64*k)
    for w in words:
        assert all(w[i] == w[16*(i//16) + (2*(i%16) ^ (31 if i%16>=8 else 0))]
                   for i in range(16*k))
    spec = []
    for s in range(16):
        row = [sum((-1 if ch == '-' else 1)*(-1)**((i & s).bit_count())
                   for i,ch in enumerate(w)) for w in words]
        assert sum(x*x for x in row) == (64*k+60 if s == 0 else 60)
        spec.append([a//2 for a in row])
    if k == 9:
        assert spec == [[-5,7,7,6]]+[[3,-1,-1,-2]]*15
    return dict(k=k,plane=plane,shifts=16*k,negative_counts=list(map(len,negatives)),
                spectrum=spec)


if __name__ == '__main__':
    assert __debug__
    file = Path(__file__).with_name('edge16.json')
    rows = [verify(case) for case in json.loads(file.read_text('utf8'))['cases']]
    assert [(r['k'],r['plane']) for r in rows] == [(k,False) for k in (1,3,5,7,9)]+[(9,True)]
    out = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
               certificate=sha256(file.read_bytes()).hexdigest(),cases=rows)
    print([(r['k'],r['plane'],r['shifts']) for r in rows])
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
