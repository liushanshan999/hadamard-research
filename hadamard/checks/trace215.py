"""Extend the 43-point witnesses to the trivial Klein character on C5 x C43."""
from functools import cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import numpy as np

from twist860 import blocks, slot


def read(name):
    return json.loads(Path(__file__).with_name(name).read_text('utf8'))


tables = [t for case in read('cycle860.json')['cases'] if case['twist'] for t in case['tables']]
traces = read('trace43.json')['results']
locations = [7]+[slot[z] for z in range(1,43)]
orient = [1]+[1 if z in blocks[slot[z]] else -1 for z in range(1,43)]
digits = {s:[(a,b,c,a*a+2*b*b+2*c*c) for a,b,c in product(range(-2,3),repeat=3)
             if a+2*b+2*c==s] for s in range(-10,11)}


def origins(row,u):
    a,b = row
    sign = lambda i: 1-2*((43-i)//2%2)
    x = (sign(a[0])+3*sign(b[0]))//2
    y = (u[7]-x)//4
    assert x+4*y==u[7] and 2*y-(1 if a[1]%3==1 else -1) in (-3,3)
    return x,y


def intervals(v):
    return sum(i==2 for i in v),sum(i!=-2 for i in v)


def constraints(row,u):
    a,b = row
    x,y = origins(row,u)
    target = (a[0]+3*b[0]-2*x)//12
    sign = 1-2*((43-a[0])//2%2)
    n0 = (a[0]-sign+42)//12
    n1 = (a[1]-(1 if a[1]%3==1 else -1)+42)//6
    return x,y,target,n0,n1


def enumerate_rows(row,u,e):
    x,y,target,n0,n1 = constraints(row,u)
    seq = []
    def visit(t,budget,sign):
        j = len(seq)
        if j==7:
            if budget or t:
                return
            a,b,c,_ = zip(*seq)
            for v,w in [(a,n0),(b+c,n1)]:
                lo,hi = intervals(v)
                if not lo<=w<=hi:
                    return
            yield (a+(x,),b+(y,),c+(y,))
            return
        if abs(t)>2*(7-j) or budget<0:
            return
        for r in digits[u[j]]:
            a,b,c,cost = r
            if cost<=budget and (sign or b<=c):
                seq.append(r)
                yield from visit(t-a,budget-cost,sign or b!=c)
                seq.pop()
    yield from visit(target,e,False)


def expand(raw):
    a,b,c = raw[:,:,locations].transpose(1,0,2)
    b,c = np.where(np.array(orient)>0,b,c),np.where(np.array(orient)>0,c,b)
    return np.stack((a,b,c,c,b),axis=1)


def batch(row,u,cost):
    raw = np.array(list(enumerate_rows(row,u,cost)),dtype=np.int16).reshape(-1,3,8)
    full = expand(raw)
    keys = np.zeros(len(raw),dtype=np.int64)
    # Negation and simultaneous multiplication by six merge all z-shifts
    # into seven classes. The seventh follows by the sum of the others.
    for r in blocks[:6]:
        h = (full*np.roll(full,r[0],axis=2)).sum(axis=(1,2))
        assert np.all(abs(h)<512)
        keys = 1024*keys+h
    return raw,keys


def match(data):
    idx = sorted(range(4),key=lambda j:len(data[j][0]))
    idx[1],idx[3] = idx[3],idx[1]
    (a,x),(b,y),(c,z),(d,w) = (data[j] for j in idx)
    if not len(a):
        return
    # Bound memory even for very unbalanced samples.
    for lo in range(0,len(a),max(1,1500000//len(b))):
        start = (x[lo:lo+max(1,1500000//len(b)),None]+y).ravel()
        ix = np.argsort(start)
        keys = start[ix]
        step = max(1,500000//len(d))
        for base in range(0,len(c),step):
            target = (-z[base:base+step,None]-w).ravel()
            pos = np.searchsorted(keys,target)
            hits = np.flatnonzero(keys[np.minimum(len(keys)-1,pos)]==target)
            for j in hits:
                l,m = divmod(int(ix[pos[j]]),len(b))
                r,s = divmod(int(j),len(d))
                result = np.stack((a[lo+l],b[m],c[base+r],d[s]))[np.argsort(idx)]
                yield result


def verify(raw,table,trace):
    f = expand(raw)
    assert np.array_equal(f.sum(axis=1),trace['full'])
    assert np.array_equal(f.sum(axis=2),[(np.array(a)+3*np.array(b))//2 for a,b in table])
    assert np.all(abs(f)<=2)
    for y,z in product(range(5),range(43)):
        assert (f*np.roll(f,(y,z),axis=(1,2))).sum()==863*(y==z==0)
    return raw.tolist()


def search(i):
    table = tables[i]
    trace = traces[int(i>=7)]
    uu = trace['rows']
    mids = [origins(row,u) for row,u in zip(table,uu)]
    budget = 863-sum(x*x+4*y*y for x,y in mids)
    assert budget%6==0
    budgets = []
    for row,u in zip(table,uu):
        _,_,t,_,_ = constraints(row,u)
        parity = (sum(u[:7])-t)//2
        mod4 = sum(x%2 for x in u[:7])+2*parity
        budgets.append([j for j in range(14,56) if (j-mod4)%4==0])
    costs = [v for v in product(*budgets) if sum(v)==budget//6]
    # One low energy row on each side reduces the pair lists.
    costs.sort(key=lambda c:sum((x-y)**2 for x,y in zip(c,[20,48,20,48])))
    @cache
    def candidates(j,e):
        return batch(table[j],uu[j],e)
    for cut in costs:
        data = [candidates(j,e) for j,e in enumerate(cut)]
        print('table',i,'energy',cut,'rows',[len(v) for v,_ in data],flush=True)
        for v in match(data):
            result = verify(v,table,trace)
            print('match',i,cut,flush=True)
            return dict(index=i,energy=cut,rows=result)
    return None


if __name__=='__main__':
    assert __debug__
    results = [search(i) for i in [3,7]]
    inputs = {s:sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
              for s in ('twist860.py','cycle860.json','trace43.json')}
    data = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
                inputs=inputs,blocks=blocks,results=results)
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
