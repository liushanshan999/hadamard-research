"""Recover twisted Klein signs over the four even C5 x C43 projections."""
from functools import cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from random import Random
import json
import numpy as np

from walsh860 import bits, check_projection, compatible, pieces, read, tables, zero_rows
from walsh_lift import effect, encode, recover, reduce_col, rev, verify


def pair_keys(u,v,right):
    # Encode the 21 parities and the seven sums modulo four.  The desired
    # total on the latter is -3 = 1 (mod 4).
    lo = bits(u)[:,None]^bits(v)
    hi = np.zeros_like(lo)
    if right:
        lo ^= (1<<21)-1
    for j in range(7):
        part = slice(3*j,3*j+3)
        h = u[:,part].sum(axis=1)[:,None]+v[:,part].sum(axis=1)
        hi = 4*hi+((1-h if right else h)%4)
    return (hi<<21)+lo


def short_list(d,e):
    a,b = len(d),len(e)
    n = min(a,max(200,60000//b))
    m = min(b,max(200,60000//n))
    return d[:n],e[:m]


def zerolayer(rows,params):
    data = [zero_rows(tuple(r[0]),p[2],p[4]) for r,p in zip(rows,params)]
    idx = sorted(range(4),key=lambda j:len(data[j][0]))
    idx[1],idx[3] = idx[3],idx[1]
    a,b,c,d = [data[i][1] for i in idx]
    a,b = short_list(a,b)
    c,d = short_list(c,d)
    left = pair_keys(a,b,False).ravel()
    right = pair_keys(c,d,True).ravel()
    order = np.argsort(left,kind='stable')
    keys = left[order]
    pos = np.searchsorted(keys,right)
    for hit in np.flatnonzero(keys[np.minimum(len(keys)-1,pos)]==right):
        p,q = divmod(int(order[pos[hit]]),len(b))
        r,s = divmod(int(hit),len(d))
        sel = [0]*4
        for i,j in zip(idx,(p,q,r,s)):
            sel[i] = j
        h = 1+sum(v[1][j] for v,j in zip(data,sel))
        assert not np.any(h%2) and not np.any(h.reshape(7,3).sum(axis=1)%4)
        values = np.stack([v[0][j] for v,j in zip(data,sel)])
        yield values,encode(h//2)


def normal(pivots,v):
    for j in sorted(pivots,reverse=True):
        if v>>(j-1)&1:
            v ^= pivots[j][0]
    return v


def masks(x,y,params):
    base = np.zeros_like(y)
    paired,single = [],[]
    for i,p in enumerate(params):
        base[i,0] = p[5][0]+p[5][1]-y[i,0]
        for block in pieces:
            free = [tuple(s*z%43 for z in block) for s in (1,-1) if y[i,s*block[0]]==0]
            if not free:
                continue
            for r in free:
                base[i,r[2]] = 2
            cols = [0]
            for k in (0,1):
                h = np.zeros_like(y)
                h[i,block[k]] = h[i,block[2]] = 1
                col = effect(x,y,h)
                assert effect(x,y,rev(h))==col
                cols.append(col)
            item = i,free,cols
            (paired if len(free)==2 else single).append(item)
    pivots = {}
    kernel = []
    for j,(_,_,cols) in enumerate(paired):
        for k,v in enumerate(cols[1:]):
            w,m = reduce_col(pivots,v,1<<(2*j+k))
            if w:
                pivots[w.bit_length()] = w,m
            else:
                kernel.append(m)
    # Each single orbit has just three valid masks.  Solve those in the
    # quotient by the paired-orbit span, where at most four bits remain.
    ways = {0:(0,[])}
    for _,_,cols in single:
        nxt = {}
        for v,choices in ways.values():
            for k,w in enumerate(cols):
                nxt.setdefault(normal(pivots,v^w),(v^w,choices+[k]))
        ways = nxt
    linear = dict(pivots)
    for _,_,cols in single:
        for v in cols[1:]:
            w,_ = reduce_col(linear,v,0)
            if w:
                linear[w.bit_length()] = w,0
    assert len(linear)==28
    assert len(ways)<=1<<(len(linear)-len(pivots))
    return base,paired,single,pivots,kernel,ways


def positions(group,goal,x,y,rng):
    base,paired,single,pivots,kernel,ways = group
    target = goal^effect(x,y,(base-y)//2)
    v,choice = ways[normal(pivots,target)]
    rest,mask = reduce_col(pivots,target^v,0)
    assert not rest
    for m in kernel:
        if rng.randrange(2):
            mask ^= m
    w = np.zeros_like(base)
    w[:,0] = base[:,0]
    for (i,free,_),k in zip(single,choice):
        w[i,free[0][(k-1)%3]] = 2
    for j,(i,free,_) in enumerate(paired):
        code = (mask>>(2*j))&3
        k = rng.randrange(3)
        u,v = ((k,k),(0,2),(1,2),(0,1))[code]
        if rng.randrange(2):
            u,v = v,u
        w[i,free[0][u]] = w[i,free[1][v]] = 2
    assert effect(x,y,(w-y)//2)==goal
    return w


@cache
def signs(n,total):
    assert (n+total)%2==0 and abs(total)<=n
    return 2*np.array([[k in subset for k in range(n)]
                       for subset in combinations(range(n),(n+total)//2)],dtype=np.int16)-1


def balance(a,w,y,params):
    # For each row, list every sign assignment with the required sum and
    # retain a witness for each attainable nonzero-C5, zero-C43 shift.
    ways = {0:[]}
    for v,r,u,p in zip(a,w,y,params):
        support = np.flatnonzero(r[1:])+1
        fixed = sum(int(u[s*b[0]])//2 for b in pieces for s in (1,-1))
        patterns = signs(len(support),p[3]-fixed)
        batch = np.zeros((len(patterns),43),dtype=np.int16)
        batch[:,0] = r[0]
        batch[:,support] = 2*patterns
        b = (batch*(2*v+batch+2*rev(batch))).sum(axis=1)
        vals,indices = np.unique(b,return_index=True)
        nxt = {}
        for z,t in ways.items():
            for k,j in zip(vals,indices):
                nxt.setdefault(z+int(k),t+[batch[j]])
        ways = nxt
    return np.stack(ways[-4]) if -4 in ways else None


def solve(z,entry,i):
    rows = entry['rows']
    f = np.array(check_projection(rows)[0])
    params = [compatible(v,r,t) for v,r,t in zip(f.tolist(),rows,tables[i])]
    x,y = f[:,0],f[:,1]
    group = masks(x,y,params)
    rng = Random(21500+i)
    offset = effect(x,y,(group[0]-y)//2)
    for a,goal in zerolayer(rows,params):
        if normal(group[3],goal^offset) not in group[5]:
            continue
        for _ in range(32):
            w = balance(a,positions(group,goal,x,y,rng),y,params)
            if w is None:
                continue
            sig = recover(f,a,w,tables[i])
            hist = verify(sig)
            assert np.array_equal(sig.sum(axis=1),2*f)
            for k in range(4):
                for j in range(5):
                    val = (sig*np.roll(sig[:,np.arange(4)^k],j,axis=2)).sum()
                    assert val==3452*(j==k==0)-16*(k==0)+4
            print('table',i,'paired rank',len(group[3]),'exact',hist[0],flush=True)
            return dict(projection=z,table=i,paired=len(group[1]),single=len(group[2]),
                        paired_rank=len(group[3]),quotient_size=len(group[5]),
                        histogram=sorted(hist.items()),
                        signs=[''.join('+' if v>0 else '-' for v in r.ravel()) for r in sig])
    raise ArithmeticError('No balanced lift found for table '+str(i))


if __name__=='__main__':
    assert __debug__
    entries = read('even215.json')['results']
    results = [solve(j,v,i) for j,v in enumerate(entries) for i in v['tables']]
    assert sorted(r['table'] for r in results)==list(range(11))
    inputs = {s:sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
              for s in ('cycle860.json','even215.json','walsh860.py','walsh_lift.py')}
    out = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),inputs=inputs,results=results)
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
