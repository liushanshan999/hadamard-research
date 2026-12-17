"""Enumerate binary A with AA*=1+e chi3 chi23 in F3[C3 x C23]."""
from collections import Counter, defaultdict
from itertools import product
from time import perf_counter


MASK=(1<<23)-1
ZERO=(0,0)
ONE=(1,0)


def rot(u,k):
    return ((u<<k)|(u>>(23-k)))&MASK


def minus(u):
    return u[1],u[0]


def add(u,v):
    a,b=u
    c,d=v
    y=MASK^a^b
    z=MASK^c^d
    return (a&z)|(c&y)|(b&d),(b&z)|(d&y)|(a&c)


def shift(u,k):
    return rot(u[0],k),rot(u[1],k)


def bits(z):
    while z:
        u=z&-z
        yield u.bit_length()-1
        z^=u


def scale(u,d):
    return tuple(sum(1<<(k*d%23) for k in bits(x)) for x in u)


def star(u):
    return scale(u,-1)


def mul(u,v):
    t=ZERO
    for k in bits(u[0]):
        t=add(t,shift(v,k))
    for k in bits(u[1]):
        t=add(t,minus(shift(v,k)))
    return t


def power(u,k):
    y=ONE
    while k:
        if k&1:
            y=mul(y,u)
        k>>=1
        u=mul(u,u)
    return y


def representative():
    y=(3,1<<2)
    u=mul(y,power(star(y),177145))
    assert mul(u,star(u))==ONE
    assert all(power(u,n) not in [(1<<j,0) for j in range(23)] for n in (2,3851))
    return u


def canonical():
    g=representative()
    y=ONE
    count=0
    for j in range(7702):
        indices={j*pow(3,k,7702)*s%7702 for k in range(11) for s in (1,-1)}
        if min(indices)==j:
            count+=1
            assert mul(y,star(y))==ONE
            yield y,len(indices)
        y=mul(y,g)
    assert count==352 and y in [(1<<j,0) for j in range(23)]


def kernel(u,zeros,skew):
    table={}
    basis=[]
    for i in range(1,12):
        w=((1<<i)|(1<<(23-i)),0)
        v=tuple(z&zeros for z in add(shift(u,i),shift(u,23-i)))
        while v!=ZERO:
            j=(v[0]|v[1]).bit_length()-1
            if v[1]>>j&1:
                v,w=minus(v),minus(w)
            if j not in table:
                table[j]=(v,w)
                break
            a,b=table[j]
            v,w=add(v,minus(a)),add(w,minus(b))
        else:
            basis.append(w)
    start=skew
    v=tuple(x&zeros for x in mul(u,start))
    while v!=ZERO:
        j=(v[0]|v[1]).bit_length()-1
        if j not in table:
            return iter(())
        a,b=table[j]
        if v[1]>>j&1:
            a,b=minus(a),minus(b)
        v,start=add(v,minus(a)),add(start,minus(b))
    def span(i,start):
        if i==len(basis):
            yield start
        else:
            for _ in range(3):
                yield from span(i+1,start)
                start=add(start,basis[i])
    return span(0,start)


def character(j):
    return 1 if pow(j,11,23)==1 else -1 if j else 0


def check(a,e):
    # If the other row is rotated by j the actual column lag is -j.
    for i,j in product(range(3),range(23)):
        c=sum((a[k]&rot(a[(k+i)%3],j)).bit_count() for k in range(3))
        assert (c+e*i*character(j))%3==int(not (i or j))


def classify(u,counts,e=0):
    zeros=MASK^u[0]^u[1]
    if zeros.bit_count()==22:
        assert u[1]==0
        if not e:
            yield (u[0],0,0)
        return
    vstar=star(u)
    tr=[add(shift(vstar,i),shift(u,(-i)%23)) for i in range(23)]
    table=defaultdict(list)
    def build(z,x,r):
        if z==0:
            table[r].append(x)
            return
        b=z&-z
        build(z^b,x,r)
        build(z^b,x|b,add(r,tr[b.bit_length()-1]))
    build(zeros,0,ZERO)
    skew=tuple(sum(1<<j for j in range(1,23) if e*character(j)==a) for a in (1,-1))
    for l in kernel(u,zeros,skew):
        counts['L']+=1
        v=mul(l,u)
        assert not ((v[0]|v[1])&zeros)
        a=(v[0]&u[0])|(v[1]&u[1])
        b=(v[1]&u[0])|(v[0]&u[1])
        w=b^u[1]
        ls=star(l)
        needed=add(mul(l,ls),add(l,ls))
        for i in bits(w):
            needed=add(needed,minus(tr[i]))
        for z in table.get(needed,()):
            yield ((u[0]^a^b)|z,(a^u[1])|z,w|z)


def main(e=0):
    if not __debug__:
        raise RuntimeError('run without -O')
    counts=Counter()
    weights=Counter()
    labelled=Counter()
    for u,m in canonical():
        counts['U']+=m*23
        counts['affine']+=1
        for a in classify(u,counts,e):
            check(a,e)
            w=tuple(sorted(t.bit_count() for t in a))
            weights[w]+=1
            labelled[w]+=m*69
    print(counts)
    print('weights',sorted(weights.items()))
    print('labelled',sum(labelled.values()),sorted(labelled.items()))
    if not e:
        assert counts==dict(U=177146,affine=352,L=301547)
        assert sum(weights.values())==23 and len(weights)==12
        assert sum(labelled.values())==32016
    else:
        assert counts==dict(U=177146,affine=352,L=301441)
        assert sum(weights.values())==24 and len(weights)==15
        assert sum(labelled.values())==34983
    surviving=[]
    for w in sorted(weights):
        assert sorted((23-2*x)%3 for x in w)==[0,2,2]
        n=sum(w)
        fifth=(5*(69-2*n)-98)//3
        assert 3*fifth==5*(69-2*n)-98
        if 2*fifth*fifth>2762:
            continue
        a,b,c=(23-2*x for x in w)
        if (a-b)**2+(a-c)**2+(b-c)**2>3452:
            continue
        surviving.append(w)
    assert len(surviving)==(8 if e else 6)
    print('S3 matching centers',surviving)
    return weights,labelled,surviving


if __name__=='__main__':
    start=perf_counter()
    p,a,s=main()
    q,b,t=main(1)
    assert (q,b,t)==main(-1)
    print('non-reflection class',len(p+q),sum((a+b+b).values()),len(set(s+t)))
    assert len(p+q)==20 and sum((a+b+b).values())==101982 and len(set(s+t))==10
    print(round(perf_counter()-start,2),'seconds')
