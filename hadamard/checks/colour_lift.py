"""Orient odd columns by a binary linear system, then test correlations exactly."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random
import json


def system(colour):
    p=len(colour)
    r=p//2
    assert 2*r+1==p and colour[0]==-1 and all(0<=c<4 for c in colour[1:])
    eq=[]
    base=[1]*p
    labels=[0]+[1<<(min(i,p-i)-1) for i in range(1,p)]
    for t in range(1,r+1):
        edges=[(i,(i+t)%p) for i in range(1,p) if colour[i]==colour[(i+t)%p]]
        base[-t]=1 if len(edges)%2 else -1
        eq.append(edges)
    out=[]
    for t,edges in enumerate(eq,1):
        val=(1+base[-t])//2
        mask=labels[t]*val
        for i,j in edges:
            mask^=labels[i]^labels[j]
            val+=base[i]*base[j]
        assert val%2==0
        out.append(mask|((val//2%2)<<r))
    return out,base


def linear(eq):
    r=len(eq)
    a=eq.copy()
    pivots=[]
    for i in range(r):
        k=len(pivots)
        j=next((j for j in range(k,r) if a[j]>>i&1),None)
        if j is None:
            continue
        a[k],a[j]=a[j],a[k]
        for l in range(r):
            if l!=k and a[l]>>i&1:
                a[l]^=a[k]
        pivots.append(i)
    if any(a[len(pivots):]):
        return None,[]
    particular=sum((a[k]>>r)<<i for k,i in enumerate(pivots))
    basis=[(1<<j)|sum(((a[k]>>j)&1)<<i for k,i in enumerate(pivots))
           for j in range(r) if j not in pivots]
    return particular,basis


def rows(c,base,word):
    p=len(c)
    signs=[1]+[base[i]*(-1 if word>>(min(i,p-i)-1)&1 else 1) for i in range(1,p)]
    return tuple(sum((1<<i) for i in range(p) if (signs[i]<0)^(c[i]==k)) for k in range(4))


def values(words,p):
    mask=(1<<p)-1
    return tuple(p-sum((w^((w<<t | w>>(p-t))&mask)).bit_count() for w in words)//2
                 for t in range(1,p//2+1))


def exhaustive(p):
    r=p//2
    stats=Counter()
    for tail in product(range(4),repeat=p-1):
        c=(-1,)+tail
        mat,base=system(c)
        a,b=linear(mat)
        allowed=[] if a is None else [a]
        for v in b:
            allowed+=[w^v for w in allowed]
        expected={rows(c,base,w) for w in allowed}
        actual=set()
        for word in range(1<<(p-1)):
            signs=[1]+[1-2*(word>>(i-1)&1) for i in range(1,p)]
            z=rows(c,signs,0)
            if not any(x%4 for x in values(z,p)):
                actual.add(z)
        assert actual==expected
        if tail==tail[::-1]:
            assert a is not None and not b and base==[1]*p
        stats[len(actual)]+=1
    return dict(p=p,count=sum(stats.values()),sign_cases=1<<(p-1),solutions=sorted(stats.items()))


def random_test(p,count):
    rand=Random(p)
    results=[]
    r=p//2
    for refl in (False,True):
        stats=Counter()
        best=None
        for _ in range(count):
            colours=[rand.randrange(4) for _ in range(r if refl else p-1)]
            if refl:
                colours+=colours[::-1]
            c=[-1]+colours
            mat,base=system(c)
            a,b=linear(mat)
            if refl:
                assert a is not None and not b and base==[1]*p
                assert all(x%(1<<r)==1<<i for i,x in enumerate(mat))
            if a is None:
                stats['none']+=1
                continue
            stats[str(len(b))]+=1
            for w in [a]+[a^s for s in b]:
                z=rows(c,base,w)
                corr=values(z,p)
                assert not any(x%4 for x in corr)
                score=sum(x*x for x in corr)
                if best is None or score<best['energy']:
                    best=dict(energy=score,peak=max(map(abs,corr)),bits=[hex(x) for x in z])
        print(p,refl,stats,best and best['energy'],flush=True)
        results.append(dict(p=p,reflection=refl,trials=count,dimensions=stats,best=best))
    return results


if __name__=='__main__':
    assert __debug__
    data=dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
              exhaustive=[exhaustive(p) for p in (3,5,7)],
              trials=[random_test(p,n) for p,n in [(23,256),(47,128),(863,32)]])
    print(data['exhaustive'])
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
