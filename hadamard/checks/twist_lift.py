"""Binary field parametrization and lifting of the trivial V x C5 character."""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import json

from twist860 import blocks, slot, unfold, corr, choices, signature


@cache
def fieldmul(a,b):
    # Discard the trivial constituent by choosing the representative
    # supported away from zero. The identity element then has all seven bits.
    u,v = unfold(a),unfold(b)
    assert not u[0] and not v[0] and sum(x*y for x,y in zip(u,v))%2==0
    return sum((sum(u[i]*v[h[0]-i] for i in range(43))%2)<<j for j,h in enumerate(blocks))


def trace(a):
    return a.bit_count()%2


def word(a,b):
    return (a^(127*b))|(b<<7)


def patterns():
    for u,v in product(range(128),repeat=2):
        if trace(u)!=1 or trace(v)!=0 or trace(fieldmul(u,v))!=1:
            continue
        x = 127^u^v^fieldmul(u,u)^fieldmul(u,v)^fieldmul(v,v)
        yield x,x^u,x^v,x^127^u^v


def rank(cols):
    pivots = {}
    for w in cols:
        while w:
            j = w.bit_length()
            if j not in pivots:
                pivots[j] = w
                break
            w ^= pivots[j]
    return len(pivots)


def check_field():
    for a in range(128):
        assert fieldmul(a,127)==a
        assert fieldmul(a,a)==sum((a>>slot[22*b[0]%43]&1)<<i for i,b in enumerate(blocks))
        assert len({fieldmul(a,b) for b in range(128)})==(128 if a else 1)
    lines = list(patterns())
    assert len(lines)==len(set(lines))==2016
    assert len({a^b for a,b,_,_ in lines})==63
    spans = Counter()
    basis = [(1<<i)^64 for i in range(6)]
    for row in lines:
        assert tuple(map(trace,row))==(0,1,0,0)
        cols = [fieldmul(a,t) for a,t in product(row,basis)]
        step = [x^fieldmul(t,t) for x,t in zip(cols,basis*4)]
        spans[rank(step),rank(cols)]+=1
    assert spans=={(7,7):2016}
    print('ranks',spans,flush=True)
    return lines,sorted(spans.items())


def center(table):
    def sign(z):
        return 1-2*((43-z)//2%2)
    return [(sign(a[0])+3*sign(b[0]))//2+2*(1 if a[1]%3==1 else -1)
            for a,b in table]


def check(table,lines):
    opts = [choices(a[0],b[0]) for a,b in table]
    mid = center(table)
    totals = [(sum(a)+3*sum(b))//2 for a,b in table]
    for s in product((-6,6),repeat=4):
        center4 = [x+y for x,y in zip(mid,s)]
        assert all((n-t)%6==0 for n,t in zip(totals,center4))
        for row in lines:
            ws = [word(x,t%2) for x,t in zip(row,center4)]
            assert all(x in o for x,o in zip(ws,opts))
            assert all((t+6*(w&127).bit_count()-n)%12==0 for t,w,n in zip(center4,ws,totals))
            assert sum(t*t+6*(w&127).bit_count() for t,w in zip(center4,ws))%8==863%8
        # All choices of the central signs have the same residues mod 4.
        if s==(-6,)*4:
            for row in lines:
                ws = [word(x,t%2) for x,t in zip(row,center4)]
                assert [sum(z)%4 for z in zip(*(signature(w) for w in ws))]==[3]+[0]*7
    return dict(centers=16,mid=mid,totals=totals,parity_patterns=len(lines))


if __name__=='__main__':
    assert __debug__
    file = Path(__file__).with_name('cycle860.json')
    tables = [t for case in json.loads(file.read_text('utf8'))['cases']
              if case['twist'] for t in case['tables']]
    rows,ranks=check_field()
    data=dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
              inputs=sha256(file.read_bytes()).hexdigest(),
              dependency=sha256(file.with_name('twist860.py').read_bytes()).hexdigest(),
              ranks=ranks,tables=[check(t,rows) for t in tables])
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
