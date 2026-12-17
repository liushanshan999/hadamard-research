"""Verify the two integer projections and filter the y=0 Klein signs."""
from collections import defaultdict, Counter
from functools import cache
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import json
import numpy as np


def read(name):
    return json.loads(Path(__file__).with_name(name).read_text('utf8'))


def triples():
    remaining = set(range(1,43))
    out = []
    while remaining:
        x = min(remaining)
        orbit = [x,6*x%43,36*x%43]
        out.append(orbit)
        remaining.difference_update(orbit)
        remaining.difference_update(43-j for j in orbit)
    return out


pieces = triples()
reps = [j for r in pieces for j in r]
signs = list(product((-1,1),repeat=4))
choices = {k:[v for v in signs if sum(v)==2*k] for k in range(-2,3)}
tables = [t for case in read('cycle860.json')['cases'] if case['twist'] for t in case['tables']]


def extend(row):
    a,b,c = row
    assert a[7] in range(-2,3) and b[7]==c[7] and b[7] in range(-2,3)
    f = [[None]*43 for _ in range(5)]
    for y in range(5):
        f[y][0] = b[7] if y else a[7]
        for j,r in enumerate(pieces):
            for z in r:
                f[y][z] = (a,b,c,c,b)[y][j]
                f[y][-z] = (a,c,b,b,c)[y][j]
    return f


def check_projection(rows):
    f = [extend(row) for row in rows]
    assert all(-2<=v<=2 and v==r[2*y%5][-z]==r[y][6*z%43]
               for r in f for y,line in enumerate(r) for z,v in enumerate(line))
    u = [[sum(col) for col in zip(*r)] for r in f]
    assert all(sum(x[i]*x[i-h] for x in u for i in range(43))==863*(h==0) for h in range(43))
    for h,k in product(range(5),range(43)):
        assert sum(r[y][z]*r[y-h][z-k] for r in f for y in range(5)
                   for z in range(43))==863*(h==k==0)
    return f,u


def central(x,s):
    opts = [w for w in choices[x] if w[1]==w[2]==w[3] and (s-w[0])%3==0]
    assert len(opts)<=1
    return opts[0] if opts else None


def counts(values,target):
    dp = Counter({0:1})
    for x in values:
        nd = Counter()
        for t,n in dp.items():
            for v in choices[x]:
                nd[t+v[0]]+=n
        dp = nd
    return dp[target]


def compatible(f,row,tab):
    a,b,c = row
    s,t = tab
    if any(2*sum(v)!=h+3*k for v,h,k in zip(f,s,t)):
        return None
    v,w = central(a[7],s[0]),central(b[7],s[1])
    if not v or not w or (s[0]-v[0])%6:
        return None
    x,y = (s[0]-v[0])//6,(s[1]-w[0])//3
    n,m = counts(a[:7],x),counts(b[:7]+c[:7],y)
    return (n,m,x,y,v,w) if n*m else None


def corr(r):
    return np.stack([(r*np.roll(r,h,axis=-1)).sum(axis=-1) for h in reps],axis=-1)


@cache
def zero_rows(a,x,v):
    def line(w):
        l = [0]*43
        l[0] = v[0]+v[1]-a[7]
        for i,r in enumerate(pieces):
            for j,h in enumerate(r):
                l[h]=l[-h]=w[i][0]+w[i][j+1]-a[i]
        return l
    s = np.array([line(w) for w in product(*(choices[z] for z in a[:7]))
                  if sum(t[0] for t in w)==x],dtype=np.int16)
    base = np.array(extend((a,a,a))[0])
    diff = corr(s)-corr(base)
    assert np.all(diff%4==0)
    d = diff//4
    return s,d


def bits(v):
    return (v%2)@(1<<np.arange(v.shape[-1]))


def zero_filter(rows,params):
    data = [zero_rows(tuple(r[0]),p[2],p[4]) for r,p in zip(rows,params)]
    assert all(len(s)==p[0] for (s,_),p in zip(data,params))
    order = sorted(range(4),key=lambda j:len(data[j][0]))
    order[1],order[3]=order[3],order[1]
    a,b,c,d = [bits(data[i][1]) for i in order]
    pairs = defaultdict(list)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            pairs[int(x^y)].append((i,j))
    counts = Counter(mod8=0,mod16=0)
    survivors = []
    goal = (1<<21)-1
    for i,x in enumerate(c):
        for j,y in enumerate(d):
            for k,l in pairs.get(int(x^y)^goal,()):
                counts['mod8']+=1
                sel = [0]*4
                for t,r in zip(order,(k,l,i,j)):
                    sel[t]=r
                h = 1+sum(line[1][r] for line,r in zip(data,sel))
                assert not np.any(h%2)
                if np.any(h.reshape(7,3).sum(axis=1)%4):
                    continue
                counts['mod16']+=1
                survivors.append([''.join(str(int(line[0][r][z])+2) for z in [0]+reps)
                                  for line,r in zip(data,sel)])
    return counts,survivors


def solve():
    traces=read('trace43.json')
    witnesses=read('trace215.json')
    out = []
    for k,item in enumerate(witnesses['results']):
        rows = item['rows']
        f,u = check_projection(rows)
        assert u==traces['results'][k]['full']
        for i,tab in enumerate(tables):
            params = [compatible(v,r,t) for v,r,t in zip(f,rows,tab)]
            if not all(params):
                continue
            n,m = (prod(z[j] for z in params) for j in range(2))
            filt,left = zero_filter(rows,params)
            print(k,i,n,m,filt,flush=True)
            out.append(dict(projection=k,table=i,zero=n,other=m,counts=filt,survivors=left))
    return out


if __name__=='__main__':
    assert __debug__
    results = solve()
    inputs = {s:sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
              for s in ('cycle860.json','trace43.json','trace215.json')}
    data = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
                inputs=inputs,blocks=pieces,results=results)
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='utf8')
