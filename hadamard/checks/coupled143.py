"""Order-three invariance on C13 with simultaneous inversion on C6 x C13."""
from collections import Counter,defaultdict
from functools import cache
from itertools import product,combinations_with_replacement
from math import prod
from pathlib import Path
import json
import numpy as np


def cell_table():
    table=defaultdict(list)
    fixed=defaultdict(list)
    for v in product([-11,-9,-1,1,9,11],repeat=5):
        a,*w=v
        s=a+3*sum(w)
        if abs(s)>23:
            continue
        r=(a,)+tuple(w[next(i for i in range(4) if (j*pow(2,-i,13))%13 in [1,3,9])]
                     for j in range(1,13))
        cost=(sum(x*x for x in r)-13)//40
        table[s].append((cost,r))
        if r[1:]==r[:0:-1]:
            fixed[s].append((cost,r))
    return {k:sorted(v) for k,v in table.items()},{k:sorted(v)for k,v in fixed.items()}


table,fixed=cell_table()


@cache
def options(pure=False):
    rows=defaultdict(list)
    end=table if pure else fixed
    for a,b,c,d in product(end,table,table,end):
        v=(a,b,c,d,c,b)
        if v>v[3:]+v[:3] or not 0<=sum(v)<=58:
            continue
        x=tuple(sum(t*v[(i+j)%6] for i,t in enumerate(v))for j in range(4))
        if 6*x[0]-sum(v)**2<=100:
            rows[x].append(v)
    return rows


def patterns(pure=False):
    rows=options(pure)
    pairs=defaultdict(list)
    for x,y in combinations_with_replacement(rows,2):
        pairs[tuple(a+b for a,b in zip(x,y))].append((x,y))
    seen=set()
    for p,v in pairs.items():
        q=tuple(x-y for x,y in zip([592,572,572,572],p))
        for (a,b),(c,d) in product(v,pairs.get(q,[])):
            for w in product(*(rows[j]for j in (a,b,c,d))):
                t=tuple(sorted(w))
                if t not in seen:
                    seen.add(t)
                    yield t


@cache
def costs(row,pure=False):
    a,b,c,d,*_=row
    end=table if pure else fixed
    groups=[end[a],table[b],table[c],end[d]]
    counts=[Counter(x for x,y in g)for g in groups]
    out=Counter()
    for i,j,k,l in product(*counts):
        h=i+2*j+2*k+l
        if h<=73:
            out[h]+=prod(g[x] for g,x in zip(counts,[i,j,k,l]))
    return out


shifts=[(i,j) for i in range(4) for j in (0,1,2,4,8)]
target=np.array([3232 if (i,j)==(0,0) else -220 if i==0 else 44 for i,j in shifts])


def encode(v):
    return sum(int(x)<<(16*i) for i,x in enumerate(v))


def contributions(row,budget):
    a,b,c,d,*_=row
    words=[]
    for i,r in fixed[a]:
        for j,s in table[b]:
            if i+2*j>budget:
                break
            for k,t in table[c]:
                if i+2*(j+k)>budget:
                    break
                for l,u in fixed[d]:
                    if i+2*(j+k)+l>budget:
                        break
                    words.append((r,s,t,u,t[:1]+t[:0:-1],s[:1]+s[:0:-1]))
    out=defaultdict(set)
    for start in range(0,len(words),4096):
        batch=np.array(words[start:start+4096],dtype=np.int32)
        sig=np.stack([(batch*np.roll(batch,(i,j),axis=(1,2))).sum(axis=(1,2))
                      for i,j in shifts],axis=1)
        for v in sig[(np.abs(sig-target)<=(3232-sig[:,0])[:,None]).all(axis=1)]:
            out[int(v[0])].add(encode(v))
    return out,len(words)


def match(order,data):
    groups=[data[row][0] for row in order]
    goal=encode(target)
    count=hits=0
    for x,y,z in product(*groups[:3]):
        w=3232-x-y-z
        if w not in groups[3]:
            continue
        count+=1
        a,b,c,d=sorted((m[k]for m,k in zip(groups,(x,y,z,w))),key=len)
        left={i+j for i,j in product(a,d)}
        if any(goal-i-j in left for i,j in product(b,c)):
            hits+=1
    return dict(order=order,partitions=count,hits=hits)


if __name__=='__main__':
    p=list(patterns())
    bound=Counter()
    for w in p:
        budget=73-sum(min(costs(v))for v in w)
        for v in w:
            bound[v]=max(bound[v],min(costs(v))+budget)
    data={v:contributions(v,b)for v,b in bound.items()}
    size=sum(n for d,n in data.values())
    assert size==sum(sum(n for k,n in costs(v).items() if k<=b)for v,b in bound.items())
    cases=[match(w,data) for w in p]
    result=dict(profiles=len(p),rows=len(data),words=size,cases=cases)
    print(len(p),len(data),size,sum(x['partitions']for x in cases),sum(x['hits']for x in cases))
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
