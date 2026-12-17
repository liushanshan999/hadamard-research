"""Aggregate and independently check the C3-direction reflection census."""
from collections import Counter
from pathlib import Path
from subprocess import Popen,PIPE
from sys import argv
from plane25_center import representative


def check(w,v):
    points=[(i,t) for i in range(3) for t in range(23)]
    A={(i,t) for i,t in points if v[i]>>t&1}
    B={((-i)%3,t) for i,t in A}
    assert sorted(sum(x==i for x,t in A) for i in range(3))==list(w)
    for a,b in points:
        val=sum(((x+a)%3,(t+b)%23) in D for D in (A,B) for x,t in D)
        assert val%3==2*int(not (a or b))


def run(program):
    if not __debug__:
        raise RuntimeError('run without -O')
    assert representative()==(427649,6842472)
    child=Popen([str(program.resolve())],stdout=PIPE,text=True)
    counts=Counter()
    total=0
    for v in child.stdout:
        if v.startswith('count'):
            print(v.strip(),flush=True)
        elif v.startswith('complete'):
            total=int(v.split()[8])
            print(v.strip(),flush=True)
        else:
            a,b,c,n,x,y,z=map(int,v.split())
            k=(a,b,c)
            assert k not in counts
            check(k,(x,y,z))
            counts[k]=n
    status=child.wait()
    assert status==0 and total==sum(counts.values())
    assert total==6370051986 and len(counts)==159
    cl=Counter()
    s3={}
    for w,n in counts.items():
        assert sorted(a%3 for a in w)==[0,0,1]
        cl[sum(w)]+=n
        F=(5*(69-2*sum(w))-98)//3
        if 2*F**2>2762:
            continue
        if 4*sum((i-j)**2 for r,i in enumerate(w) for j in w[r+1:])>3452:
            continue
        s3[w]=n
    print('by size',sorted(cl.items()))
    print('S3',sum(s3.values()),len(s3))
    assert sum(s3.values())==3738711180 and len(s3)==82


if __name__=='__main__':
    run(Path(argv[1]) if len(argv)>1 else Path(__file__).with_suffix('.exe'))
