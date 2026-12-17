"""Recheck the 13-channel directly on C6 x C13, with no Gauss sums."""
from collections import defaultdict
from functools import cache
from itertools import product
from pathlib import Path
import json
import numpy as np


def encode(v):
    return sum(int(x) << (16*i) for i,x in enumerate(v))


def build():
    labels=[0 if j==0 else 1 if j in {i*i%13 for i in range(13)} else 2 for j in range(13)]
    # All possible sums on an 11-fiber having two five-point orbits.
    values=sorted({x+5*y+5*z for x,y,z in product((-1,1),repeat=3)})
    table=defaultdict(list)
    for a in product(values,repeat=3):
        v=tuple(a[j] for j in labels)
        table[sum(v)].append(v)
    return table


pool=build()
shifts=[(i,j) for i in range(4) for j in (0,1,2)]
target=np.array([3232 if (i,j)==(0,0) else -220 if i==0 else 44 for i,j in shifts])


@cache
def contributions(row):
    data=[np.array(pool[s],dtype=np.int32) for s in row]
    n=int(np.prod([len(x) for x in data]))
    keys=set()
    for offset in range(0,n,8192):
        idx=np.arange(offset,min(offset+8192,n))
        parts=[]
        for a in data:
            idx,r=np.divmod(idx,len(a))
            parts.append(a[r])
        words=np.stack(parts,axis=1)
        energy=(words*words).sum(axis=(1,2))
        words=words[energy<=3232]
        vs=np.stack([(words*np.roll(words,(i,j),axis=(1,2))).sum(axis=(1,2))
                     for i,j in shifts],axis=1)
        # Every other word contributes at most its energy at every lag.
        keep=(np.abs(target-vs)<=(3232-vs[:,0])[:,None]).all(axis=1)
        keys.update(tuple(map(int,v)) for v in vs[keep])
    by_energy=defaultdict(set)
    for v in keys:
        by_energy[v[0]].add(encode(v))
    return by_energy


def test(pattern):
    data=[contributions(tuple(row)) for row in pattern]
    goal=encode(target)
    pairs=0
    for x,y,z in product(*data[:3]):
        w=3232-x-y-z
        if w not in data[3]:
            continue
        a,b,c,d=sorted([v[e] for v,e in zip(data,(x,y,z,w))],key=len)
        left={i+j for i,j in product(a,d)}
        assert not any(goal-i-j in left for i,j in product(b,c))
        pairs+=1
    return pairs


if __name__=='__main__':
    cases=json.loads(Path(__file__).with_name('twin143.json').read_text(encoding='utf8'))
    results=[test(c['order']) for c in cases['order143_cases']]
    print('profiles, energy partitions, matches:',len(results),sum(results),0)
    Path(__file__).with_suffix('.json').write_text(json.dumps(dict(shifts=shifts,
        target=target.tolist(),partitions=results,matches=0),indent=2)+'\n',encoding='utf8')
