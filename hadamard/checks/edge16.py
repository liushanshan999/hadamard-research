"""Reconstruct q=16 examples from four signed arrays, then verify every shift."""
from collections import defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
import json

from five16 import orbit_table, vectors


def group(k,plane):
    def add(i,j):
        return (i+j)%3+3*((i//3+j//3)%3) if plane else (i+j)%k
    neg=[next(y for y in range(k) if not add(x,y)) for x in range(k)]
    return add,neg


@cache
def pools(k,plane,t,center,goal):
    add,neg=group(k,plane)
    reps=[x for x in range(k) if x<neg[x]]
    rows=defaultdict(list)
    for r in product((-1,1),repeat=k):
        corr=tuple(sum(r[x]*r[add(x,h)] for x in range(k)) for h in reps)
        sym=tuple(r[h]+r[neg[h]] for h in reps)
        rows[sum(r),r[0]].append((r,corr,sym))
    a,b,c=[rows[t[i],center[i]] for i in range(3)]
    d=rows[t[3],-1]+rows[t[3],1]
    left=defaultdict(list)
    for r,s in product(a,b):
        sig=tuple(x+y for x,y in zip(r[1]+r[2],s[1]+s[2]))
        left[sig].append((r[0],s[0]))
    result=[]
    for r,s in product(c,d):
        key=tuple(goal-x-y for x,y in zip(r[1],s[1]))+tuple(-x for x in r[2])
        for u,v in left.get(key,()):
            result.append((u,v,r[0],s[0]))
    return result


def join(pool,k):
    def code(w):
        return sum(((v+1)//2) << (3*(k*i+j)) for i,row in enumerate(w)
                   for j,v in enumerate(row))
    target=sum(2 << (3*i) for i in range(4*k))
    order=sorted(range(4),key=lambda j:len(pool[j]))
    a,b,c,d=([code(w) for w in pool[i]] for i in order)
    if not a:
        return 0,None
    # Split by the signs of the first row to keep memory bounded.
    byrow=[]
    for words in [a,b,c,d]:
        h=defaultdict(list)
        for i,v in enumerate(words):
            h[v%(1 << (3*k))].append((v,i))
        byrow.append(h)
    left=defaultdict(list)
    for u,v in product(byrow[0],byrow[3]):
        left[u+v].append((u,v))
    right=defaultdict(list)
    for u,v in product(byrow[1],byrow[2]):
        right[target%(1 << (3*k))-u-v].append((u,v))
    for x in sorted(left.keys() & right.keys(),key=lambda z:len(left[z])+len(right[z])):
        for u,v in left[x]:
            for start in range(0,len(byrow[0][u]),80):
                idx={p+q:(i,j) for (p,i),(q,j) in product(byrow[0][u][start:start+80],byrow[3][v])}
                for s,t in right[x]:
                    for (p,i),(q,j) in product(byrow[1][s],byrow[2][t]):
                        found=idx.get(target-p-q)
                        if found is not None:
                            z=[None]*4
                            for label,pos in zip(order,(found[0],i,j,found[1])):
                                z[label]=pool[label][pos]
                            return 1,z
    return 0,None


def verify(w,k,plane):
    add,_=group(k,plane)
    orbits=orbit_table()['orbits']
    f=[]
    for i in range(4):
        row=[]
        for j in range(k):
            v=[u[i][j] for u in w]
            assert sum(v)==0
            a=v[0]
            label=v[1:].index(a)
            row.append([a if j==0 and i<3 else -a]+
                       [-a if x in orbits[label] else a for x in range(1,16)])
        f.append(row)
    for r,s in product(range(k),range(16)):
        value=sum(row[j][x]*row[add(j,r)][x^s] for row in f for j in range(k) for x in range(16))
        assert value==(4 if s else -60 if r else 64*k)
    return [''.join('+' if v==1 else '-' for block in row for v in block) for row in f]


def search(k,plane):
    v=vectors(16,-1)
    cases=[]
    for t in vectors(16*k,3):
        if sorted(t[:3])!=list(t[:3]) or t[3]<0:
            continue
        p0=pools(k,plane,t,(1,1,1),0)
        for abc in combinations_with_replacement(v,3):
            if any(sum(col) for col in zip(t,*abc)):
                continue
            for ordered in sorted(set(permutations(abc))):
                other=[pools(k,plane,z,tuple(1 if i==a else -1 for i in range(3)),-4)
                       for a,z in enumerate(ordered)]
                data=[p0]+other
                vals=list(map(len,data))
                print(k,plane,t,ordered,vals,flush=True)
                hits,example=join(data,k)
                print('found',bool(hits),flush=True)
                cases.append(dict(t=t,other=ordered,pools=vals,found=bool(hits)))
                if example is not None:
                    return dict(size=k,plane=plane,cases=cases,f=verify(example,k,plane))
    return dict(size=k,plane=plane,cases=cases,f=None)


if __name__=='__main__':
    assert __debug__
    cases=[search(k,False) for k in (1,3,5,7,9)]+[search(9,True)]
    result=dict(cases=cases,sources={f:sha256(Path(__file__).with_name(f).read_bytes()).hexdigest()
                for f in ('edge16.py','five16.py')})
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
