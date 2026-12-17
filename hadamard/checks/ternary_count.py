"""Recount the C3 projections of the 27-point exceptional case by multiplicity."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from itertools import product
import json

from five16 import bounds, triple_options


def total():
    ts = bounds()[1][-1]['triples'][0]
    sizes = []
    bins = []
    for j,t in enumerate(ts):
        counts = {}
        for v in triple_options(t,j):
            # Only two entries per triple are needed. The third is forced.
            h = sum(x << (6*k) for k,x in enumerate(v[3:5]+v[6:8]+v[9:11]))
            counts.setdefault(v[:2],[]).append(h)
        sizes.append(sum(map(len,counts.values())))
        bins.append(counts)
    def sums(i,a,b):
        for (u,v),start in bins[i].items():
            end = bins[i+1].get((a-u,b-v))
            if end:
                for x,y in product(start,end):
                    yield x+y
    hits = 0
    check = [0,0]
    for a,b in product(range(-18,20,2),repeat=2):
        left = Counter(sums(0,a,b))
        right = Counter(sums(2,-a,-b))
        check[0]+=sum(left.values())
        check[1]+=sum(right.values())
        hits += sum(n*right.get(-h,0) for h,n in left.items())
    assert check==[sizes[0]*sizes[1],sizes[2]*sizes[3]]
    for u,v,w in product(range(-9,10,2),repeat=3):
        z=-u-v-w
        assert abs(u+v)+abs(u+w)+abs(u+z)==2*max(map(abs,(u,v,w,z)))
    return dict(sizes=sizes,pairs=check,hits=hits,
                sources={f:sha256(Path(__file__).with_name(f).read_bytes()).hexdigest()
                         for f in ['five16.py','ternary_count.py']})


if __name__=='__main__':
    result=total()
    print(result)
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
