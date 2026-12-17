"""Twisted C5 x C43 projections with even noncentral y != 0 entries."""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json
import numpy as np

from trace43 import coeff, slots, values, verify
from trace215 import expand
from twist_lift import fieldmul, patterns, word
from twist860 import blocks
from walsh860 import check_projection, compatible, tables


def schema(table):
    def center(z):
        return 1 - 2*((43-z)//2 % 2)
    out = []
    for a,b in table:
        x = (center(a[0])+3*center(b[0]))//2
        s = (a[0]+3*b[0])//2
        t = (a[1]+3*b[1])//2
        y, = [k for k in range(-2,3) if (k-t)%6==0]
        assert abs(2*y-(1 if a[1]%3==1 else -1))==3
        assert (s-x)%6==0
        out.append((x,y,(s-x)//6,(t-y)//6,s+4*t,x+4*y))
    return tuple(out)


def reps():
    # Squaring the four parity words simultaneously is multiplication by 2
    # on C43, permuting the seven six-point orbits cyclically.
    words = list(patterns())
    done = set()
    for j,p in enumerate(words):
        if p not in done:
            yield j,p
            for _ in range(7):
                done.add(p)
                p = tuple(fieldmul(v,v) for v in p)
    assert done==set(words)


def match(data):
    (a,x),(b,y),(c,z),(d,w) = data
    start = (x[:,None]+y).ravel()
    goal = (863*coeff[0]-z[:,None]-w).ravel()
    # Both lists share the low two bits. Filter by the next 44 bits in
    # two passes. Only exact hash matches go to the integer verifier.
    lut = np.zeros(1<<22,dtype=bool)
    mask = len(lut)-1
    p,q = start,goal
    for k in (2,24):
        lut.fill(False)
        lut[p>>k&mask] = True
        q = q[lut[q>>k&mask]]
        lut.fill(False)
        lut[q>>k&mask] = True
        p = p[lut[p>>k&mask]]
    hits = np.intersect1d(p,q)
    if not len(hits):
        return
    ix = np.flatnonzero(np.isin(start,hits))
    iy = np.flatnonzero(np.isin(goal,hits))
    for i,j in product(ix,iy):
        if start[i]!=goal[j]:
            continue
        s,t = divmod(int(i),len(b))
        m,n = divmod(int(j),len(d))
        u = np.stack([a[s],b[t],c[m],d[n]]).tolist()
        full = [[v[k] for k in slots] for v in u]
        if all(sum(v[h]*v[h-r[0]] for v in full for h in range(43))==0
               for r in blocks):
            yield u,full


def split(u,profile):
    x,t,s,h,_,_ = profile
    base = [(i+2)%4-2 for i in u[:7]]
    pos = [j for j,v in enumerate(base) if v==-2]
    n = s-sum(base)
    assert n%4==0
    if not 0<=n//4<=len(pos):
        return
    for pick in combinations(pos,n//4):
        a = tuple(2 if j in pick else v for j,v in enumerate(base))
        r = tuple((v-w)//4 for v,w in zip(u,a))
        assert sum(r)==h
        if all(abs(z)<=2 for z in r):
            yield a+(x,),r+(t,)


def check_key(a,r):
    x = np.array(a)[slots]
    v = np.array([(x*np.roll(x,b[0])).sum() for b in blocks])
    return v+8*r[-1]*np.array(r[:7])


@cache
def complete(a,r,extra):
    # r = c+d, with c,d in {-1,0,1}. An extra pair uses c=-d != 0.
    places = [j for j,w in enumerate(r[:7]) if not w]
    opts = []
    for pick in combinations(places,extra):
        pairs = [[(2*c,2*(w-c)) for c in (-1,0,1)
                  if abs(w-c)<=1 and (w or bool(c)==(j in pick))]
                 for j,w in enumerate(r[:7])]
        for data in product(*pairs):
            b,c = zip(*data)
            if b<=c:
                opts.append([a,b+(r[7],),c+(r[7],)])
    raw = np.array(opts,dtype=np.int16).reshape(-1,3,8)
    f = expand(raw)
    h = np.zeros(len(raw),dtype=np.int64)
    for j,b in enumerate(blocks[:6]):
        h += coeff[j+1]*(f*np.roll(f,b[0],axis=2)).sum(axis=(1,2))
    return raw,h


def pairmatch(data):
    idx = sorted(range(4),key=lambda j:len(data[j][0]))
    idx[1],idx[3] = idx[3],idx[1]
    (a,x),(b,y),(c,z),(d,w) = (data[j] for j in idx)
    if not len(a):
        return
    start = (x[:,None]+y).ravel()
    ids = np.argsort(start)
    keys = start[ids]
    goal = (-z[:,None]-w).ravel()
    pos = np.searchsorted(keys,goal)
    for t in np.flatnonzero(keys[np.minimum(len(keys)-1,pos)]==goal):
        l,m = divmod(int(ids[pos[t]]),len(b))
        h,k = divmod(int(t),len(d))
        yield np.stack((a[l],b[m],c[h],d[k]))[np.argsort(idx)]


def lift(u,profile,stats):
    opts = [list(split(z,p)) for z,p in zip(u,profile)]
    if not all(opts):
        return
    stats['split'] += 1
    energy = sum(sum(v*v for v in o[0][0][:7]) for o in opts)
    assert (136-energy)%8==0
    count = (136-energy)//8
    vals = [[check_key(*z) for z in o] for o in opts]
    for sel in product(*(range(len(o)) for o in opts)):
        chosen = [o[j] for o,j in zip(opts,sel)]
        left = count-sum(abs(v) for _,r in chosen for v in r[:7])
        if left<0 or left%2:
            continue
        stats['energy']+=1
        if np.any(sum(v[j] for v,j in zip(vals,sel))%16):
            continue
        stats['mod16']+=1
        for cuts in product(*(range(min(r[:7].count(0),left//2)+1) for _,r in chosen)):
            if sum(cuts)!=left//2:
                continue
            data = [complete(a,r,e) for (a,r),e in zip(chosen,cuts)]
            for hit in pairmatch(data):
                rows = hit.tolist()
                f,test = check_projection(rows)
                assert test==[[z[j] for j in slots] for z in u]
                assert all(w%2==0 for line in f for row in line[1:] for w in row[1:])
                fits = [i for i,t in enumerate(tables)
                        if all(compatible(v,r,k) for v,r,k in zip(f,rows,t))]
                if fits:
                    yield dict(u=u,rows=rows,tables=fits,nonzero=count)


def search(index,bound,pattern=None):
    profile = schema(tables[index])
    totals = [p[-2] for p in profile]
    center = [p[-1] for p in profile]
    stats = Counter()
    for k,(j,p) in enumerate(reps()):
        if pattern is not None and pattern!=j:
            continue
        data = [values(word(x,t%2)&127,n,t,bound) for x,n,t in zip(p,totals,center)]
        for u,full in match(data):
            stats['trace']+=1
            verify(full,totals)
            for hit in lift(u,profile,stats):
                if index not in hit['tables']:
                    continue
                hit.update(pattern=j,stats=stats,index=index,bound=bound)
                print('pattern',j,'tables',hit['tables'],'nonzero',hit['nonzero'],flush=True)
                return hit
        if k%10==0:
            print(index,bound,k,j,stats,flush=True)
    print(index,bound,stats,flush=True)
    return None


if __name__=='__main__':
    assert __debug__
    # Reproduce the hits without scanning previously searched words.
    assert len(list(reps()))==288
    results = [search(i,34,j) for i,j in [(0,114),(1,13),(7,126),(8,199)]]
    assert sorted(i for r in results for i in r['tables'])==list(range(11))
    inputs = {s:sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
              for s in ('cycle860.json','trace43.py','trace215.py','twist_lift.py',
                        'twist860.py','walsh860.py')}
    out = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
               inputs=inputs,blocks=blocks,results=results)
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
