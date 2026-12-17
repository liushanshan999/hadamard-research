"""Exact fourth-degree obstruction for four synchronous prime cycles."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import comb
from pathlib import Path
import json
import shell3


def small_types():
    # D4 triality gives the same graph and negation on all three minuscule orbits.
    yield from (v for v in shell3.types() if v[0].startswith(('A1.','A2.','A3.','A4.')))
    yield 'D4',F(1),True,[(-2,0,F(3,8)),(0,1,F(1,2)),(6,0,F(1,8))]


def small_kernel():
    from unittest.mock import patch
    original = list(small_types())
    with patch.object(shell3,'types',lambda:original):
        tab = shell3.table()
    assert len(tab)==177
    assert [(k,v) for k,v in tab if v>=F(27,64)]==[(('D4',)*3,F(27,64))]
    return len(tab)


def mul(a,b):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(len(a))]


def power(a,n):
    b = [1]+[0]*(len(a)-1)
    while n:
        if n%2:
            b = mul(b,a)
        a = mul(a,a)
        n //= 2
    return b


def moments(n,r,t):
    a = 2*n*(n-23)+r
    b = 4*n*(n*n-69*n+1208)//3+2*(n-24)*r-t
    q = 16*comb(n,4)+2*n-2*n*(8*comb(n,3)-96*comb(n,2)+600*n-2624)
    q += a*(4*comb(n,2)-96*n+1176)-b*(2*n-72)
    return a,b,q


def verify_series(n):
    theta = [1,2,0,0,2]
    x = [0,1,-24,300,-2624]
    assert mul(power(theta,8),[1]+[-16*i for i in x[1:]])==[1,0,240,0,2160]
    for r,t in [(0,0),(11835,385017),(2345789,4321654321)]:
        a,b,q = moments(n,r,t)
        co = [1,-2*n,a,-b,0]
        poly = [sum(co[i]*power(x,i)[j] for i in range(5)) for j in range(5)]
        assert mul(power(theta,n),poly)==[1,0,r,t,q]
    # Reciprocal cusp, coefficient of q^2 after removing the leading q^{-2}.
    u = mul(power([1,2,0],4),power([1,-2,0],4))
    assert mul([1,0,-24],power([1,0,1],8))==u


def shapes(p):
    for k in [(),(1,),(2,),(1,1),(3,),(2,1),(1,1,1),(4,),(3,1),(2,2),(2,1,1),(1,1,1,1)]:
        for eps in product((0,1),repeat=len(k)):
            t = tuple(p*i+j for i,j in zip(k,eps))
            if sorted(t,reverse=True)==list(t):
                yield t


def bound(p,ts):
    n = 4*p
    h = n-sum(v-1 for v in ts)
    rr = sum(v*(v-1) for v in ts)
    r = rr+6*h
    low = 2*sum(3*comb(v,4) for v in ts)+sum(u*(u-1)*v*(v-1) for u,v in combinations(ts,2))
    total = sum(ts)
    z0 = 128*comb(h+2,3)//37
    z1 = sum(2*v*(h+1)*32*v//(4*v-h-1) for v in ts)
    z2 = 14*4*comb(total,2)
    z3 = 2*sum(max(comb(v,3),comb(v,2)*(total-v)) for v in ts)
    z3 += 2*sum(a*b*c for a,b,c in combinations(ts,3))
    z3 = min(z3,4*comb(total,2)*max(ts,default=0)//3)
    t = z0+z1+z2+z3
    a,b,q = moments(n,rr,t)
    assert b>0
    c_low = max(low-q,64*b-4096*a+8192*64*n-64**4)
    d = n-96
    # M1^2 <= 2^48 (M1 + c R), M1 >= (n-96)c.
    c_top = 2**48*(d+r)//(d*d)
    return dict(slots=ts,rest=h,root_min=rr,root_max=r,
                cubic_parts=[z0,z1,z2,z3],cubic_max=t,quartic_min=low,
                b_min=b,c_min=c_low,c_max=c_top,gap=c_low-c_top)


def poly_bounds(p,shape):
    ts = tuple(p*k+e for k,e in shape)
    n = 4*p
    h = n-sum(v-1 for v in ts)
    total = sum(ts)
    rr = sum(v*(v-1) for v in ts)
    r = rr+6*h
    low = sum(6*comb(v,4) for v in ts)+sum(u*(u-1)*v*(v-1) for u,v in combinations(ts,2))
    z0 = F(128,37)*comb(h+2,3)
    z1 = 65*total*(h+1)
    z2 = 56*comb(total,2)
    z3 = 0
    for (k,e),v in zip(shape,ts):
        # The two arguments differ in sign according to 4*v-3*total-2.
        if 4*k>3*sum(j for j,_ in shape):
            z3 += 2*comb(v,3)
        else:
            z3 += 2*comb(v,2)*(total-v)
    z3 += 2*sum(a*b*c for a,b,c in combinations(ts,3))
    if len(shape)==4:
        z3 = F(4,3)*comb(total,2)*ts[0]
    a,b,q = moments(n,rr,z0+z1+z2+z3)
    c = low-q if ts else 64*b-4096*a+8192*64*n-64**4
    d = n-96
    rhs = 2**48*(d+(F(51,100) if ts else 1)*r)
    return (b,c,c*rr-5000*2**50 if ts else 1,c*d*d-rhs)


def interval():
    data = []
    for ts in shapes(727):
        shape = [divmod(v,727) for v in ts]
        values = [poly_bounds(p,shape) for p in range(727,736)]
        diffs = []
        for col in zip(*values):
            row = []
            while len(col)>1:
                row.append(col[0])
                col = [y-x for x,y in zip(col,col[1:])]
            assert col==[0] and row[7]==0
            assert all(y>=0 for y in row) and row[0]>0,(ts,row)
            diffs.append([str(y) for y in row[:7]])
        data.append(dict(shape=shape,differences=diffs))
    return data


if __name__=='__main__':
    assert __debug__
    k = small_kernel()
    verify_series(3452)
    rows = [bound(863,t) for t in shapes(863)]
    for s in rows:
        print(s['slots'],s['gap'],s['cubic_max'],s['c_min'],s['c_max'])
    print('least',min(s['gap'] for s in rows))
    assert all(s['gap']>0 for s in rows)
    polys = interval()
    print('positive Newton expansions',len(polys)*4)
    out = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
               dependency=sha256(Path(shell3.__file__).read_bytes()).hexdigest(),
               kernels=k,p=863,shapes=rows,from_prime=727,interval=polys)
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
