"""Fifteen-point cyclic column orbits for the sharp q=16 core."""
from collections import Counter
from hashlib import sha256
from itertools import permutations, product
from pathlib import Path
import json
import numpy as np


W = np.array([[-3,-1,-1,-2],[-1,3,2,-1],[-1,-2,3,1],[-2,1,-1,3]],dtype=np.int64)


def symmetric5():
    a = np.array([(x,y,z,z,y) for x,y,z in product(range(-3,4,2),repeat=3)
                  if x+2*y+2*z==1])
    z = a[np.indices((len(a),)*4).reshape(4,-1).T]
    for t in range(3):
        score = (z*np.roll(z,t,axis=2)).sum(axis=(1,2))+12
        z = z[score==(64 if t==0 else 0)]
    return z


def class3():
    a = np.array([x for x in product(range(-5,6,2),repeat=3) if sum(x)==1])
    v = np.indices((len(a),)*4).reshape(4,-1).T
    z = a[v[((a*a).sum(axis=1)[v]).sum(axis=1)==44]]
    encode = lambda w: w.reshape(len(w),-1) @ (6**np.arange(12))
    keep = (encode(z)<encode(np.roll(z,1,axis=2))) & (encode(z)<encode(np.roll(z,2,axis=2)))
    assert len(z)==4617 and keep.sum()==1539
    return z[keep]


def adjacency(z,m,edge):
    n,p = len(z),z.shape[2]
    v = np.einsum('ij,bjk->bik',m,z).reshape(n,-1)
    ok = np.ones((n,n),dtype=bool)
    for t in range(p):
        l,r = np.where(ok) if t else (None,None)
        x = np.roll(z,-t,axis=2).reshape(n,-1)
        a = x@v.T if t==0 else (x[l]*v[r]).sum(axis=1)
        if edge:
            a += (15//p)*m.sum()
            yes = (a%64==32) & (abs(a)<=32*(15//p))
        else:
            yes = a==0
        if not t:
            ok = yes
        else:
            ok[l,r] = yes
    return ok


def graph(z,parity):
    h = np.array([[1,*v] for v in product((-1,1),repeat=3) if np.prod(v)==parity])
    assert np.array_equal(h@h.T,4*np.eye(4))
    adj = {}
    for i,j in permutations(range(8),2):
        if i>j:
            continue
        cross = i<4<=j
        m = h[i%4,:,None]*(W.T if cross else np.eye(4,dtype=np.int64))*h[j%4,None,:]
        a = adjacency(z,m,cross)
        adj[i,j],adj[j,i] = a,a.T
    return adj


def cliques(adj,n,subset=range(8)):
    def rec(dom,used):
        if not dom:
            yield tuple(used[i] for i in subset)
            return
        i = min(dom,key=lambda j:len(dom[j]))
        for k in dom[i]:
            d = {}
            for j,v in dom.items():
                if i!=j:
                    a = v[adj[i,j][k,v]]
                    if not len(a):
                        break
                    d[j] = a
            else:
                used[i] = int(k)
                yield from rec(d,used)
    yield from rec({i:np.arange(n) for i in subset},{})


if __name__ == '__main__':
    assert __debug__ and np.array_equal(W.T@W,15*np.eye(4))
    v = np.array(list(product([-1,1],repeat=4)))
    assert np.array_equal((v@W.T@v.T)%4==2,v.prod(axis=1)[:,None]==v.prod(axis=1))
    z = class3()
    b = np.array([any((u[:,i]==u[:,(i+1)%3]).all() for i in range(3)) for u in z])
    assert b.sum()==1
    sym = symmetric5()
    data = []
    for parity in (1,-1):
        adj = graph(z,parity)
        freq = Counter(sum(1<<i for i,k in enumerate(c) if b[k]) for c in cliques(adj,len(z)))
        assert max(m.bit_count() for m in freq)==2
        small = graph(sym,parity)
        allowed = []
        for m in range(256):
            sub = [i for i in range(8) if m>>i & 1]
            if next(cliques(small,len(sym),sub),None) is not None:
                allowed.append(m)
        best = max((m|s).bit_count() for m in freq for s in allowed)
        counts = Counter()
        for m,w in freq.items():
            counts[m.bit_count()] += w
        print(parity,counts,len(sym),max(m.bit_count() for m in allowed),best,flush=True)
        data.append(dict(parity=parity,ternary_masks=sorted(freq.items()),by_count=sorted(counts.items()),
                         quinary_masks=allowed,max_union=best))
    report = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),ternary=len(z),
                  symmetric_quinary=len(sym),cases=data)
    Path(__file__).with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
