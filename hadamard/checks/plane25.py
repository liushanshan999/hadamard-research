"""Check an S3-invariant near-pair and an integer obstruction for its fixed lines."""
from collections import Counter
from hashlib import sha256
from itertools import product


PROFILE = """
+++++++++---------+++++-++++++++---------++++++++++++++---------+++++
++--+---+-++-+-+++-+--++--++-+--+---++-+----++++-++++--+-++--+++-++++
+---+++--+-+-++++-++-+---++-+++++++--+-++-++--++++++-+--++--+-++++--+
--+-+-++---++------+--+--+--+----+-++--++++++++--++-+++-+----+--+-+-+
+---+----++++----++----++-+--+-+++-+--+-+-+++--+-+++-++++-++++++-+-+-
++----++++---+--+++---++-+-++-----++-++--++-+--++-+-++-+--+--+----+--
--+--+--++++---++--+++-+--+---+--++++---+--+++---+-+-+-++--++++---+--
++++++---+++------+++++++++++---+++------+++++-+++++---+++------+++++
+++-+--+++++++-+++-+--++--++-+--+---++++-++-++++--+++--+-++--+++-++--
+--++++-++-+-+++++++-+---++-++--+-+--+--+--+--+++-++-+--+---+--+++--+
+-+++++++++++---+--++-+--+--+----+-++--+--+++++--++-+++-+----+-++-+-+
+---++-+-++++--+-+++-+-++-+----+++----+-+-+++-----+----+--+++--+-+---
-+---+---+-+-+----+-+-+++-+---++-++-+----+++-++++++---+-+-+--+++--+--
------++-+--+-+-+---+--+++-++++--+++-+-+--------+-++--++--+--+++++-+-
""".split()


def group():
    return product(range(3),range(23),range(5),range(5))


def label(x,y):
    return tuple(sorted((x,y,(-x-y)%5)))


def obstruction(data):
    points=list(product(range(3),range(23)))
    def weight(i,t):
        z=(23*i+24*t)%69
        return int((z+6)%69<13)-int((z-28)%69<13)
    q={(i,t):weight(i,t) for i,t in points}
    assert sum(q.values())==0 and sum(v*v for v in q.values())==26
    lower=sum((1 if k%7==0 else 3)*sum(q[a,b]*(1 if row[23*((i+a)%3)+(t+b)%23]=='+' else -1)
                                      for a,b in points)**2
              for k,row in enumerate(data) if k%7<=4 for i,t in points)
    budget=3452*sum(v*v for v in q.values())-2*sum(q.values())**2
    assert (lower,budget)==(97240,89752) and lower>budget
    return lower,budget


def verify(data=PROFILE):
    if not __debug__:
        raise RuntimeError('run without -O to enable verification')
    assert len(data)==14 and all(len(row)==69 and set(row)=={'-','+'} for row in data)
    digest=sha256(''.join(data).encode()).hexdigest()
    assert digest=='46d17ebdd214c4682f093250b6f9b6b3ea6843bd7f96fbc552c5b860699ed53d'
    orbits=[label(i,i) for i in range(5)]+[label(0,1),label(0,2)]
    sizes=Counter(label(x,y) for x,y in product(range(5),repeat=2))
    assert [sizes[v] for v in orbits]==[1,3,3,3,3,6,6]
    D=[]
    for k in range(2):
        A={(i,z,x,y) for i,z,x,y in group() if data[7*k+orbits.index(label(x,y))][23*i+z]=='-'}
        assert len(A)==862
        assert all((i,z,y,x) in A and (i,z,y,(-x-y)%5) in A for i,z,x,y in A)
        assert sum(x==y for i,z,x,y in A)==156
        D.append(A)
    R={}
    central=pure=0
    for a,b,c,d in group():
        overlap=sum(((i+a)%3,(z+b)%23,(x+c)%5,(y+d)%5) in A
                    for A in D for i,z,x,y in A)
        r=3450-4*(1724-overlap)
        R[a,b,c,d]=r
        if not (a or b or c or d):
            assert r==3450
            continue
        assert (r+2)%8==0
        if c==d==0:
            central+=1
            assert (r+2)%24==0
            if not a or not b:
                pure+=1
                assert r==-2
    assert (central,pure)==(68,24)
    for a,c,d in product(range(3),range(5),range(5)):
        assert sum(R[a,b,c,d] for b in range(23))==3452*int(not (a or c or d))-46
    assert R[1,1,0,0]==22
    hits=sum(r==-2 for r in R.values())
    sq=sum((r+2)**2 for h,r in R.items() if any(h))
    assert hits==146 and sq==12548352
    return dict(sha256=digest,quotient=75,pure=pure,mod8=len(R)-1,centralMod24=central,
                exact=hits,total=len(R)-1,example=R[1,1,0,0],squaredError=sq,
                fixedLinesObstruction=obstruction(data))


if __name__=='__main__':
    print(verify())
