"""Exclude all multiplier subgroups of order 40 on the index-six core."""
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
import json
import numpy as np

from coupled143 import patterns,table,encode
from twin143 import options


def cells():
    label=[0]*13
    for j in range(3):
        for z in [1,5,8,12]:
            label[(2**j*z)%13]=j+1
    assert Counter(label)=={0:1,1:4,2:4,3:4}
    out=defaultdict(list)
    for v in product((-11,-9,-1,1,9,11),repeat=4):
        row=tuple(v[j]for j in label)
        if abs(sum(row))<=23:
            out[sum(row)].append(((sum(x*x for x in row)-13)//40,row))
    return {s:sorted(v)for s,v in out.items()}


coeff=np.array([[1,2,2,1],[1,1,-1,-1],[1,-1,-1,1],[1,-2,2,-1]],dtype=np.int32)
goal=encode([863,0,0]+[797,0,0]*3)


def contributions(choices,row,limit):
    a,b,c,d=(choices[s]for s in row[:4])
    words=[]
    for i,u in a:
        for j,v in b:
            if i+2*j>limit:
                break
            for k,w in c:
                if i+2*j+2*k>limit:
                    break
                for l,z in d:
                    h=i+2*j+2*k+l
                    if h>limit:
                        break
                    words.append((h,(u,v,w,z)))
    output=defaultdict(set)
    for offset in range(0,len(words),8192):
        costs,batch=zip(*words[offset:offset+8192])
        x=coeff@np.array(batch,dtype=np.int32)
        assert not (x%2).any()
        x//=2
        energy=(x*x).sum(axis=2)
        keep=(energy<=[863,797,797,797]).all(axis=1)
        x=x[keep]
        a1,a2,a4=[(x*np.roll(x,t,axis=2)).sum(axis=2)for t in (1,2,4)]
        sig=np.stack([energy[keep],a1-a2,a1-a4],axis=2).reshape(-1,12)
        for k,v in zip(np.array(costs)[keep],sig):
            output[int(k)].add(encode(v))
    return len(words),output


def match(data,w):
    sets=[data[r]for r in w]
    tests=hits=0
    for i,j,k in product(*sets[:3]):
        l=73-i-j-k
        if l not in sets[3]:
            continue
        tests+=1
        a,b,c,d=sorted((g[x]for x,g in zip((i,j,k,l),sets)),key=len)
        left={x+y for x,y in product(a,d)}
        if any(goal-x-y in left for x,y in product(b,c)):
            hits+=1
    return dict(order=w,partitions=tests,hits=hits)


def solve():
    # The generic row table must contain every odd cell sum in the allowed range.
    assert set(table)==set(range(-23,24,2))
    assert all(not options(13,s) or options(11,s)for s in table)
    choices=cells()
    pool=[w for w in patterns(pure=True) if all(s in choices for r in w for s in r)]
    minimum={r:sum(choices[s][0][0]for s in r)for w in pool for r in w}
    cap={r:max(73-sum(minimum[v]for v in w)+minimum[r]for w in pool if r in w)
         for r in minimum}
    data={}
    total=0
    for r in minimum:
        n,data[r]=contributions(choices,r,cap[r])
        total+=n
    cases=[match(data,w)for w in pool]
    return dict(profiles=len(pool),rows=len(data),words=total,
                partitions=sum(case['partitions']for case in cases),
                hits=sum(case['hits']for case in cases),cases=cases)


if __name__=='__main__':
    result=solve()
    print({k:v for k,v in result.items()if k!='cases'})
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
