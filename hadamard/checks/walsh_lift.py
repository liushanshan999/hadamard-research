"""Linear mod-16 / mod-4 lift to actual signs on V x C5 x C43."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random
import json
import numpy as np

from walsh860 import choices, compatible, extend, pieces, read, reps, tables


def unroll(words):
    a = np.zeros((4,43),dtype=np.int64)
    for r,w in zip(a,words):
        assert len(w)==22
        for z,s in zip([0]+reps,w):
            r[z]=r[-z]=int(s)-2
    return a


def encode(a):
    return sum(int(x%2)<<i for i,x in enumerate(a.ravel()))


def rev(x):
    return x[...,(-np.arange(43))%43]


def convolution(a,b):
    return np.stack([(a*np.roll(rev(b),z,axis=-1)).sum(axis=(-1,-2)) for z in reps],axis=-1)


def effect(x,y,h):
    # Linear parts of the zero-shift residual / 8 and nonzero-shift residual / 2.
    r = convolution(rev(y),h)+convolution(y,rev(h))
    s = convolution(x,h+rev(h))+r
    return encode(np.stack([r,s]))


def options(m):
    return {tuple((w[0]+u-2*m)//2%2 for u in w[1:]):w for w in choices[m]}


def reduce_col(pivots,v,mask):
    while v:
        j = v.bit_length()
        if j not in pivots:
            break
        a,b = pivots[j]
        v ^= a
        mask ^= b
    return v,mask


def matrix(x,y):
    # At |y|=1 the four odd masks are all available.
    cells = [(i,[z*s%43 for z in orbit]) for i in range(4)
             for orbit in pieces for s in (1,-1)]
    pivots = {}
    cols = []
    for i,r in cells:
        for k in (0,1):
            h = np.zeros_like(y)
            h[i,r[k]]=h[i,r[2]]=1
            v = effect(x,y,h)
            if abs(y[i,r[0]])==1:
                w,m = reduce_col(pivots,v,1<<len(cols))
                if w:
                    pivots[w.bit_length()]=w,m
            cols.append(v)
    assert all(not reduce_col(pivots,col,0)[0] for col in cols)
    return cells,cols,pivots


def find_masks(rng,cells,cols,pivots,x,y,param,target):
    opts = [options(int(y[i,r[0]])) for i,r in cells]
    h = np.ones_like(y)
    for i,p in enumerate(param):
        w = p[5]
        h[i,0]=(w[0]+w[1]-2*y[i,0])//2
    for i,r in cells:
        if abs(y[i,r[0]])!=2:
            h[i,r]=[0,0,1]
    init = effect(x,y,h)^target
    for _ in range(400):
        mask = 0
        v = init
        for j,op in enumerate(opts):
            if len(op)==1:
                continue
            a,b,_ = rng.choice(list(op))
            mask |= (a+2*b)<<(2*j)
            if a:
                v ^= cols[2*j]
            if b:
                v ^= cols[2*j+1]
        v,mask = reduce_col(pivots,v,mask)
        if v:
            return None
        w = np.zeros_like(y)
        for i,p in enumerate(param):
            w[i,0]=p[5][0]+p[5][1]-y[i,0]
        sums = [0]*4
        free = [[] for _ in range(4)]
        for j,(i,r) in enumerate(cells):
            a,b = (mask>>(2*j))&1,(mask>>(2*j+1))&1
            m = y[i,r[0]]
            if abs(m)==2:
                assert not a and not b
                a=b=1
            t = opts[j][a,b,1^a^b]
            w[i,r] = [t[0]+s-m for s in t[1:]]
            if m:
                sums[i] += t[0]
            else:
                free[i].append(r)
                assert t[0]==1
        for i,row in enumerate(free):
            need = sums[i]+len(row)-param[i][3]
            assert need%2==0
            if not 0<=need<=2*len(row):
                break
            for r in rng.sample(row,need//2):
                w[i,r]*=-1
        else:
            assert effect(x,y,(w-y)//2)==target
            return w
    return None


def recover(f,a,w,table):
    # The nontrivial Walsh character f0+f1-f2-f3 is followed by its two rotates.
    b = np.stack((a,w,rev(w),rev(w),w),axis=1)
    z1,z2 = (b[:,:,np.arange(43)*j%43] for j in (6,36))
    spec = np.stack([f,b,z1,z2],axis=1)
    had = np.array([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])
    signs = np.einsum('ij,fjyz->fiyz',had,spec)
    assert np.all(abs(signs)==2)
    signs //= 2
    assert np.array_equal(signs.sum(axis=-1),[[u,v,v,v] for u,v in table])
    return signs


def verify(signs):
    assert np.array_equal(signs,signs[:,:,[0,2,4,1,3],:][:,:,:,(-np.arange(43))%43])
    assert np.array_equal(signs,signs[:,[0,3,1,2],:,:][:,:,:,6*np.arange(43)%43])
    residual = np.empty((4,5,43),dtype=int)
    for k,j,h in product(range(4),range(5),range(43)):
        r = (signs*np.roll(signs[:,np.arange(4)^k],(j,h),axis=(2,3))).sum()
        residual[k,j,h]=r-(3452*(k==j==h==0)-16*(k==0)+4)
    assert np.all(residual[:,0]%16==0)
    assert np.all(residual%4==0)
    assert not np.any(residual.sum(axis=0)) and not np.any(residual.sum(axis=-1))
    # Recompute the four character correlations directly from the final signs.
    for i,chi in enumerate(((1,1,1,1),(1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1))):
        half = np.einsum('v,fvyz->fyz',chi,signs)//2
        err = np.empty((5,43),dtype=int)
        for j,h in product(range(5),range(43)):
            r = (half*np.roll(half,(j,h),axis=(1,2))).sum()
            err[j,h] = r-863*(j==h==0)+4*(i!=0)
        assert np.array_equal(4*err,np.einsum('v,vyz->yz',chi,residual))
        assert not np.any(err[0]%16) and not np.any(err[1:]%4)
        if i==0:
            assert not np.any(err)
    return Counter(map(int,residual.ravel()))


def solve(entry):
    rows = read('trace215.json')['results'][entry['projection']]['rows']
    f = np.array([extend(row) for row in rows])
    table = tables[entry['table']]
    params = [compatible(v,r,t) for v,r,t in zip(f.tolist(),rows,table)]
    x,y = f[:,0],f[:,1]
    cells,cols,pivots = matrix(x,y)
    base = np.ones_like(y)
    for i,p in enumerate(params):
        t = p[5]
        base[i,0] = (t[0]+t[1]-2*y[i,0])//2
    offset = effect(x,y,base)
    candidates = np.stack([unroll(w) for w in entry['survivors']])
    g = (candidates-x)//2
    d = 1+convolution(x,g)+convolution(g,g)
    b = convolution(y+rev(y),g)
    assert not np.any(d%2)
    goals = [encode(np.stack([u//2,v])) for u,v in zip(d,b)]
    ok = [j for j,z in enumerate(goals) if not reduce_col(pivots,z^offset,0)[0]]
    print('table',entry['table'],'rank',len(pivots),'compatible',len(ok),flush=True)
    rng = Random(860+entry['table'])
    data = dict(table=entry['table'],rank=len(pivots),soluble=len(ok))
    for j in ok:
        w = find_masks(rng,cells,cols,pivots,x,y,params,goals[j])
        if w is not None:
            sig = recover(f,candidates[j],w,table)
            counts = verify(sig)
            data.update(index=j,histogram=sorted(counts.items()),
                        signs=[''.join('+' if x>0 else '-' for x in s.ravel()) for s in sig])
            print('exact',counts[0],'of 860',flush=True)
            break
    return data


if __name__=='__main__':
    assert __debug__
    results = [solve(entry) for entry in read('walsh860.json')['results']]
    inputs = {s:sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
              for s in ('cycle860.json','trace215.json','walsh860.py','walsh860.json')}
    data = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),inputs=inputs,results=results)
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
