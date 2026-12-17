"""Compression of the remaining index-24 action (inversion on C4 x C5)."""
from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
import json

from border860 import values, rows, profiles, profile


@cache
def free_rows(s):
    data=[]
    for row in combinations_with_replacement(values,5):
        if sum(row)==s:
            cost=(sum(x*x for x in row)-5)//56
            if cost<=25:
                for v in sorted(set(permutations(row))):
                    back=v[:1]+v[:0:-1]
                    data.append((cost,v,back))
    return sorted(data)


def vector(a,b,c,d):
    # Only eight independent values after central reflection and fixing cell sums.
    m=(a,b,c,d)
    return tuple(sum(m[i][j]*m[(i+z)%4][(j+t)%5] for i in range(4) for j in range(5))
                 for z,t in [(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1)])


@cache
def vectors(n):
    s,t,_,_=profile(n)
    data=defaultdict(dict)
    for (l,a),(r,c) in product(rows(s),rows(t)):
        for k,b,d in free_rows(t):
            w=l+2*k+r
            if w>51:
                break
            v=vector(a,b,c,d)
            data[w][v]=(a,b,c,d)
    return data


def match(totals):
    goal=(2936,-516,172,172,172,172,172,172)
    data=[vectors(n) for n in totals]
    count=0
    hits=0
    witness=None
    for costs in product(*data):
        if sum(costs)!=51:
            continue
        count+=1
        a,b,c,d=sorted([t[k] for t,k in zip(data,costs)],key=len)
        left={tuple(x+y for x,y in zip(v,w)):(v,w) for v,w in product(a,d)}
        for v,w in product(b,c):
            h=tuple(g-x-y for g,x,y in zip(goal,v,w))
            if h in left:
                hits+=1
                if witness is None:
                    j,k=left[h]
                    witness=(a[j],b[v],c[w],d[k])
                break
    return dict(totals=totals,cost_patterns=count,hits=hits,witness=witness)


if __name__=='__main__':
    results=[]
    for r in profiles():
        if any(s%14==7 for n in r for s in profile(n)):
            continue
        case=match(r)
        print(r,case['cost_patterns'],case['hits'],flush=True)
        results.append(case)
    Path(__file__).with_suffix('.json').write_text(json.dumps(results,indent=2)+'\n',encoding='utf8')
