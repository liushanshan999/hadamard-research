"""Find bounded integral lifts of the trivial character over V x C5."""
from functools import cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import numpy as np

from twist860 import blocks, slot, corr
from twist_lift import patterns, word

slots = np.array([7]+[slot[j] for j in range(1,43)])
coeff = np.array([10000237,380006929,1781290337,2150199179,50036636771,
                  31000495087,1823594057137,3400782542261],dtype=np.int64)


@cache
def values(parity,total,center,bound):
    digits = [[j for j in range(-6,7) if (j%2)==(parity>>i&1)] for i in range(7)]
    rows = []
    def visit(s,e,w):
        if len(w)==6:
            if s in digits[6] and s*s<=e:
                rows.append(w+[s,center])
            return
        for j in digits[len(w)]:
            if (s-j)**2<=(6-len(w))*(e-j*j):
                visit(s-j,e-j*j,w+[j])
    visit((total-center)//6,bound,[])
    raw = np.array(rows,dtype=np.int64).reshape(-1,8)
    x = raw[:,slots]
    sig = np.stack([(x*np.roll(x,k,axis=1)).sum(axis=1)
                    for k in [0]+[b[0] for b in blocks]],axis=1)
    return raw,sig@coeff


def match(data):
    (a,u),(b,v),(c,w),(d,x) = data
    start = (u[:,None]+v).ravel()
    target = (863*coeff[0]-w[:,None]-x).ravel()
    # A modular bucket only indexes possible pairs; compare all original integers.
    k = (1<<20)-1
    keys = start & k
    hist = np.bincount(keys,minlength=k+1)
    pos = np.cumsum(hist)-hist
    order = np.argsort(keys,kind='stable')
    buckets = target & k
    ids = np.flatnonzero(hist[buckets])
    for l in range(int(hist.max())):
        if l:
            ids = ids[hist[buckets[ids]]>l]
        hits = order[pos[buckets[ids]]+l]
        for j in np.flatnonzero(start[hits]==target[ids]):
            i,q = divmod(int(hits[j]),len(b))
            r,s = divmod(int(ids[j]),len(d))
            rows = np.stack([a[i],b[q],c[r],d[s]]).tolist()
            complete = [[z[i] for i in slots] for z in rows]
            if [sum(t) for t in zip(*(corr(z) for z in complete))]==[863]+[0]*7:
                yield rows,complete


def verify(full,totals):
    assert list(map(sum,full))==totals
    assert all(len(row)==43 and all(abs(x)<=10 and x==row[6*j%43]==row[-j]
               for j,x in enumerate(row)) for row in full)
    assert [sum(z[j]*z[j-k] for z in full for j in range(43)) for k in range(43)]==[863]+[0]*42


def find(totals,center,bound):
    goal = (863-sum(x*x for x in center))//6
    assert 4*bound>=goal
    for idx,row in enumerate(patterns()):
        data = [values(word(x,t%2)&127,n,t,bound) for x,n,t in zip(row,totals,center)]
        for words,full in match(data):
            verify(full,totals)
            hit = dict(totals=totals,center=center,bound=bound,index=idx,rows=words,full=full)
            print('hit',idx,words,flush=True)
            return hit
        if idx%20==0:
            print('patterns',idx,[len(u) for u,v in data],flush=True)
    return None


if __name__=='__main__':
    assert __debug__
    result = [find([1,3,18,23],[-5,3,6,5],36),
              find([2,3,15,25],[2,3,-3,-5],38)]
    out = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
               dependencies={s:sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
                             for s in ('twist860.py','twist_lift.py')},
               blocks=blocks,results=result)
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
