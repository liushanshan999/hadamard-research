"""Count parity lifts at fixed centre via the two factors of the plane algebra."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
import numpy as np
from plane25 import PROFILE, label


def plane():
    """Verify the S3-invariant algebra splits by restriction and P + omega Q."""
    pts = list(product(range(5), repeat=2))
    orbits = [label(i, i) for i in range(5)] + [label(0, 1), label(0, 2)]
    o = {p: orbits.index(label(*p)) for p in pts}
    images = [(1, 0), (1, 1), (0, 1), (0, 1), (1, 1), (0, 1), (1, 1)]
    for i,j in product(range(7), repeat=2):
        pairs = Counter(((x+u)%5, (y+v)%5) for x,y in pts if o[x,y]==i
                        for u,v in pts if o[u,v]==j)
        h = [k for k in range(7) if pairs[orbits[k][:2]]%2]
        assert [k for k in h if k<5] == ([(i+j)%5] if max(i,j)<5 else [])
        a,b = images[i]
        c,d = images[j]
        assert tuple(sum(images[k][r] for k in h)%2 for r in range(2)) == (
            a*c^b*d, a*d^b*c^b*d)
        assert all(images[o[-x%5,-y%5]] == images[i] for x,y in pts if o[x,y]==i)


def dimensions(q, zero):
    """Return nonsingular line masks and free masks at one inverse character pair."""
    r = 4 if q%5 in (2,3) else 2
    sign = (-1)**(1+4//r)
    units = (q-1)*(q**r-1)**(4//r)
    ideal = (q*q-1)*(q**(2*r)-1)**(4//r)
    both = (ideal + sign*(q*q*zero-1))//(q*q)
    single = (units + sign*(q*zero-1))//q
    line = both - (q+1 if zero else 1)*single
    free = q**4-1 if q%3==2 else (q*q-1)**2
    return line,free


class Field:
    """F_{2^m} or its quadratic extension with w^2=w+1, for odd m."""
    def __init__(self, m, modulus, double):
        self.m, self.n, self.double = m, 1<<m, double
        self.q = self.n**(2 if double else 1)
        self.table = np.zeros((self.n,self.n), dtype=np.int32)
        v = np.arange(self.n, dtype=np.int32)
        for i in range(1,self.n):
            self.table[i] = self.table[i&(i-1)] ^ self.table[i&-i] if i&(i-1) else v
            if not i&(i-1):
                v = (v<<1) ^ ((v>>(m-1))*modulus)
        self.inverse = np.argmax(self.table==1,axis=1).astype(np.int32)
        assert np.all(self.inverse[1:]!=0)
        a = np.arange(self.n, dtype=np.int32)
        t = a.copy()
        for _ in range(m-1):
            t = self.table[t,t]^a
        assert t.max() == 1
        self.trace = t

    def mul(self, x, y):
        if not self.double:
            return self.table[x,y]
        a,b,c,d = x&(self.n-1), x>>self.m, y&(self.n-1), y>>self.m
        return (self.table[a,c]^self.table[b,d]) ^ (
            (self.table[a^b,c^d]^self.table[a,c])<<self.m)

    def inv(self, x):
        if not self.double:
            return self.inverse[x]
        a,b = x&(self.n-1),x>>self.m
        norm = self.table[a,a^b]^self.table[b,b]
        v = self.inverse[norm]
        return self.table[a^b,v] ^ (self.table[b,v]<<self.m)

    def tr(self, x):
        return self.trace[x>>self.m if self.double else x]

    def kloosterman(self):
        """Integer Walsh transform of psi(1/x), omitting x=0."""
        xs = np.arange(self.q, dtype=np.int32)
        inv = self.inv(xs)
        assert np.all(self.mul(xs[1:],inv[1:])==1)
        v = 1-2*self.tr(inv)
        v[0] = 0
        indices = np.zeros(self.q,dtype=np.int32)
        for i in range(self.q.bit_length()-1):
            h = 1<<i
            a,b = v.reshape(-1,2,h).transpose(1,0,2)
            a[:],b[:] = a+b,a-b
            indices |= self.tr(self.mul(xs,h))<<i
        K = v[indices]
        assert K[0]==-1 and int(K.astype(np.int64)@K)==self.q*(self.q-1)
        assert int(np.abs(K).max())**2<=4*self.q
        return K


def unit_pairs(field, c, h, K):
    """Number of units t with t_0=c, (t^{-1})_0=h."""
    q = field.q
    r = 4 if q%5 in (2,3) else 2
    values = K[1:].astype(np.int64)
    ext = 2*q-values*values
    if r==4:
        ext = 2*q*q-ext*ext
    weights = values*ext**(4//r)
    if c and h:
        scale = field.mul(c,h)
        j = field.mul(np.arange(1,q,dtype=np.int32),scale)
        # Three chunks keep every dot product in signed 64-bit range.
        scaled = K[j]
        term = sum(int(((weights>>k)&((1<<24)-1))@scaled)<<k for k in (0,24))
        term += int((weights>>48)@scaled)<<48
    else:
        term = sum(map(int,weights)) * (-1 if c or h else q-1)
    units = (q-1)*(q**r-1)**(4//r)
    n = units + (-1)**(1+4//r)*(q*(int(c==0)+int(h==0))-2) + term
    assert n>=0 and n%(q*q)==0
    return n//(q*q)


def compatible_defects(field, a, b, A, B, K):
    q = field.q
    if (a^b) or (A^B):
        det = int(field.mul(a,A)^field.mul(b,B))
        return unit_pairs(field,1,det,K)
    n = unit_pairs(field,0,0,K)
    return n + q*(unit_pairs(field,0,1,K) if a or A else n)


def small(field):
    """Direct inversion in F_q[C5] for q=2,4, independent of character sums."""
    q = field.q
    values = list(product(range(q),repeat=5))
    basis = np.array(values,dtype=np.int32)
    counts = Counter()
    ideal = Counter()
    images = []
    pairs = np.zeros((q,q,q**5),dtype=np.int64)
    for v in basis:
        products = np.bitwise_xor.reduce(
            [field.mul(v[i],np.roll(basis,i,axis=1)) for i in range(5)])
        ids = np.sum(products*(q**np.arange(5)),axis=1)
        np.add.at(pairs[v[0]],(basis[:,0],ids),1)
        hits = np.flatnonzero(ids==1)
        if len(hits):
            assert len(hits)==1
            counts[int(v[0]),int(basis[hits[0],0])] += 1
        images.append(frozenset(map(int,ids)))
    K = field.kloosterman()
    for c,h in product(range(q),repeat=2):
        assert counts[c,h] == unit_pairs(field,c,h,K)
    # Count independent pairs in the unit ideal by their ideal classes.
    for k,im in enumerate(images):
        ideal[values[k][0],im]+=1
    for c in (0,1):
        total = sum(n*m for (a,A),n in ideal.items() if a==c
                    for (b,B),m in ideal.items() if not b and len(A)*len(B)==q**5*len(A&B))
        dependent = sum(counts[c,h] for h in range(q))*(q+1 if not c else 1)
        assert total-dependent==dimensions(q,not c)[0]
    # Count all solutions directly by summing over the first product x*y=g,
    # then matching the second product x'*y'=1+g. Test every fixed centre.
    for a,b,A,B in product(range(q),repeat=4):
        direct = int(pairs[a,A] @ pairs[b,B,np.arange(q**5)^1])
        full = dimensions(q, a==b and A==B)[0]
        extra = compatible_defects(field,a,b,A,B,K)
        assert direct==(full+q*extra)*q**3
    print('direct check q',q,'units',sum(counts.values()),'centres',q**4)


def centre(field):
    z = 1
    for _ in range((field.n-1)//23):
        z = int(field.mul(z,2))
    assert z!=1
    w = field.n if field.double else 1
    def evaluate(row, root):
        t = 0
        for sign in reversed(row):
            t = int(field.mul(t,root)) ^ int(sign=='-')
        return t
    def value(k, inv):
        root = int(field.inv(z)) if inv else z
        omega = int(field.inv(w)) if inv else w
        t = 0
        for i in (2,1,0):
            t = int(field.mul(t,omega)) ^ evaluate(PROFILE[k][23*i:23*i+23],root)
        return t
    return tuple(value(k, rev) for rev in (False,True) for k in (0,7))


def census(field):
    q = field.q
    a,b,A,B = centre(field)
    c,d = a^b,A^B
    K = field.kloosterman()
    line,free = dimensions(q,not (c or d))
    special = compatible_defects(field,a,b,A,B,K)
    print('q',q,'centre',a,b,A,B,'full line',line,'free',free,'lower rank',special)
    return (line*free,(line+special)*free,(line+q*special)*free*q**5)


def run():
    if not __debug__:
        raise RuntimeError('run without -O')
    plane()
    for double in (False,True):
        small(Field(1,3,double))
    fields = [Field(11,2053,d) for d in (False,True)]
    lower = prod(min(prod(dimensions(f.q,z)) for z in (True,False)) for f in fields)
    assert 10**8*lower>99999976*(1<<396)
    print('uniform full-rank fraction >=',float(Fraction(lower,1<<396)))
    full,possible,solutions = map(prod,zip(*(census(f) for f in fields)))
    print('full masks',full,'possible masks',possible,'all lifts',solutions,sep='\n')
    assert full<possible<1<<396 and solutions>possible<<165


if __name__=='__main__':
    run()
