"""Check the 165-dimensional affine lift by direct binary ranks."""
from itertools import product
from plane25 import PROFILE


def bits(v):
    while v:
        u=v&-v
        yield u.bit_length()-1
        v^=u


def rank(cols):
    table={}
    for v in cols:
        while v and v.bit_length() in table:
            v^=table[v.bit_length()]
        if v:
            table[v.bit_length()]=v
    return len(table)


def point(x,i,t):
    return 69*(x%5)+23*(i%3)+t%23


def encoded(k):
    return sum((u=='-')<<i for i,u in enumerate(PROFILE[k]))


def verify():
    if not __debug__:
        raise RuntimeError('run without -O')
    rows=[(x,i,t) for x,i,t in product(range(5),range(3),range(23))]
    assert all(point(*v)==i for i,v in enumerate(rows))
    target=[(1<<point(x,i,t))^(1<<point(-x,-i,-t)) for x,i,t in rows]
    center=encoded(0)^encoded(7)
    cols=[]
    for x,i,t in product(range(1,5),range(3),range(1,23)):
        z=0
        for j in bits(center):
            a,b=divmod(j,23)
            z^=target[point(x,i-a,t-b)]^target[point(x,i-a,-b)]
        cols.append((z,x,i,t))
    ranks=[rank(z^target[point(x-1,i,t-s)]^target[point(x-1,i,-s)] for z,x,i,t in cols)
           for s in range(23)]
    assert max(ranks)==165 and ranks.count(165)==22
    print('line orbit map',len(cols),'ranks',ranks,'full',ranks.count(165))
    assert len(cols)-max(ranks)==99
    for r,t in product(range(3),range(23)):
        z=rank(target[point(0,i-r,u-t)]^target[point(0,i-r,-t)] for i,u in product(range(3),range(1,23)))
        assert z==33
    print('free maps 69 choices rank 33 each; combined kernel',6*66-165-2*33)


if __name__=='__main__':
    verify()
