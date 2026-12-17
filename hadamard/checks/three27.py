"""Additional symmetry test for the exceptional 27-point arrays."""
from collections import defaultdict
from hashlib import sha256
from itertools import product
from pathlib import Path
import json

from five16 import bounds


def action(kind):
    def digits(i):
        return (i%3,i//3%3,i//9)
    if kind=='cube':
        def add(i,j):
            return sum(3**r*((a+b)%3) for r,(a,b) in enumerate(zip(digits(i),digits(j))))
        def g(i):
            x,y,z = digits(i)
            return (x+y)%3+3*((y+z)%3)+9*z
    else:
        def add(i,j):
            return (i+j)%9+9*((i//9+j//9)%3)
        def g(i):
            return (i+3*int(kind)*(i//9))%9 + 9*((i//9+i)%3)
    pts=range(27)
    minus=[next(j for j in pts if add(i,j)==0) for i in pts]
    assert all(g(add(i,j))==add(g(i),g(j)) for i,j in product(pts,repeat=2))
    assert all(g(g(g(i)))==i for i in pts)
    fixed=[i for i in pts if g(i)==i]
    assert len(fixed)==3
    triples=[(i,g(i),g(g(i))) for i in pts if i<min(g(i),g(g(i)))]
    assert len(triples)==8
    order=fixed+[x[0] for x in triples]
    orbit={i:j for j,x in enumerate(order) for i in [x,g(x),g(g(x))]}
    reps=[h for h in order[1:] if orbit[h]<orbit[minus[h]]]
    assert len(reps)==5
    h=fixed[1]
    lines={tuple(sorted(add(i,z) for z in fixed)) for i in pts}
    outer=sorted(line for line in lines if g(line[0]) not in line)
    assert len(outer)==6
    return add,minus,orbit,reps,outer,h


def solve_group(kind,totals):
    add,minus,orbit,reps,outer,h=action(kind)
    inventory = defaultdict(list)
    pruned = defaultdict(list)
    for data in product((-1,1),repeat=11):
        row=tuple(data[orbit[i]] for i in range(27))
        corr=tuple(sum(row[i]*row[add(i,t)] for i in range(27)) for t in reps)
        neg=tuple(row[i]+row[minus[i]] for i in reps)
        assert h in reps
        item = row,corr,neg
        tag=sum(row),row[0]
        inventory[tag].append(item)
        if all(abs(sum(row[x] for x in line))==1 for line in outer):
            pruned[tag].append(item)
    def search(j,center,pool):
        t=totals[j]
        choices = [pool[t[i],center[i]] for i in range(3)]+[pool[t[3],1]+pool[t[3],-1]]
        left=defaultdict(list)
        for u,v in product(*choices[:2]):
            key=tuple(a+b for a,b in zip(u[1]+u[2],v[1]+v[2]))
            left[key].append((u,v))
        target=4 if j==0 else 0
        solutions=[]
        for u,v in product(*choices[2:]):
            key=tuple(target-a-b for a,b in zip(u[1],v[1]))+tuple(-a for a in u[2])
            for x,y in left.get(key,()):
                w=tuple(a[0] for a in (x,y,u,v))
                assert all(sum(r[i]*r[add(i,t)] for r in w for i in range(27))==target
                           for t in range(1,27))
                assert all(sum(r[i]+r[minus[i]] for r in w[:3])==0 for i in range(1,27))
                solutions.append(w)
        return list(map(len,choices)),solutions
    counts=[]
    pools=[]
    for j in range(4):
        current=[]
        for k in ([-1] if j==0 else range(3)):
            center=tuple(1 if j==0 or i==k else -1 for i in range(3))
            sizes,original=search(j,center,inventory)
            smaller,shortlist=search(j,center,pruned)
            assert original==shortlist
            counts.append(dict(column=j,center=center,before=sizes,after=smaller,hits=len(original)))
            current.extend(original)
        pools.append(current)
    print(kind,[len(v) for v in pools],flush=True)
    hit=0
    sample=None
    if all(pools):
        def encode(w):
            return sum((x+1) << (3*(27*k+i)) for k,row in enumerate(w)
                       for i,x in enumerate(row))
        target=sum(4 << (3*i) for i in range(108))
        codes=[[(encode(w),w) for w in rows] for rows in pools]
        a,b,c,d=sorted(codes,key=len)
        left=defaultdict(list)
        for (u,x),(v,y) in product(a,d):
            left[u+v].append((x,y))
        for (u,x),(v,y) in product(b,c):
            for z,t in left.get(target-u-v,()):
                assert all(sum(col)==0 for w in zip(x,y,z,t) for col in zip(*w))
                hit+=1
                if sample is None:
                    sample=[x,y,z,t]
    return dict(kind=kind,counts=counts,hits=hit,example=sample)


def solve():
    assert __debug__
    totals=bounds()[1][-1]['triples'][0]
    cases=[solve_group(k,totals) for k in ('cube',1,2)]
    return dict(sources={f:sha256(Path(__file__).with_name(f).read_bytes()).hexdigest()
                         for f in ('five16.py','three27.py')},totals=totals,cases=cases)


if __name__=='__main__':
    result=solve()
    print([c['hits'] for c in result['cases']])
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
