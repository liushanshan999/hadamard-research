"""Quotient actions at index 28 on C4 x C5 x C43."""
from collections import defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import json

from border860 import profile,profiles
from joint860 import vector


six=[x for x in range(-43,44,2) if x%12 in (5,7)]
three=[x for x in range(-43,44,2) if x%3]


def groups():
    units=list(product(range(2),range(4),range(2)))
    def add(x,y):
        return tuple((a+b)%q for a,b,q in zip(x,y,(2,4,2)))

    def classify(s):
        if (1,0,0) in s:
            return 'reflection4'
        if (0,1,0) in s or (1,1,0) in s:
            return 'five_bound'
        assert len(s)==4
        if (0,0,1) in s:
            return 'pure6' if (0,2,0) in s else 'joint6'
        if (0,1,1) in s:
            return 'uniform'
        if (1,1,1) in s:
            return 'twist'
        assert (1,0,1) in s
        return 'both'

    items=[]
    for order in [4,8]:
        for subset in combinations(units[1:],order-1):
            s=(units[0],)+subset
            if all(add(x,y) in s for x,y in product(s,repeat=2)):
                items.append(dict(order=order,subgroup=s,case=classify(s)))
    assert [sum(t['order']==j for t in items) for j in (4,8)]==[11,7]
    return items


def cost(row):
    return sum(v*v for v in row)


def hit_bit(w):
    a,b,c,d=(int(r[0]%3==2) for r in w)
    assert b==d
    return (a*c+b)%2


@cache
def candidates(s,kind):
    if kind=='free6':
        opts=(v for p in combinations_with_replacement(six,5)
              if sum(p)==s and cost(p)<=1061 for v in set(permutations(p)))
    elif kind=='fixed':
        opts=((a,b,b,b,b) for a,b in product(six,three))
    else:
        vs=six if kind=='even6' else three
        opts=((a,b,c,c,b) for a,b,c in product(vs,repeat=3))
    return sorted((cost(v),v) for v in opts if sum(v)==s and cost(v)<=2936)


def minimum(n,kind):
    a,b,c,d=options(n,kind)
    return sum(v[0][0] if v else 99999 for v in [a,b,c,d])


def options(n,kind):
    s,t,_,_=profile(n)
    typ,mid={'pure6':('even6','even6'),'joint6':('even6','free6'),
             'both':('even6','even3'),'uniform':('fixed','fixed'),
             'twist':('fixed','even3')}[kind]
    return candidates(s,typ),candidates(t,mid),candidates(t,typ),candidates(t,mid)


@cache
def records(n,kind,limit):
    a,b,c,d=options(n,kind)
    output=defaultdict(dict)
    if any(not x for x in (a,b,c,d)):
        return output
    for i,A in a:
        if i+b[0][0]+c[0][0]+d[0][0]>limit:
            break
        for k,C in c:
            if i+k+b[0][0]+d[0][0]>limit:
                break
            for j,B in b:
                if i+j+k+d[0][0]>limit:
                    break
                if kind=='joint6':
                    last=[(j,B[:1]+B[:0:-1])]
                elif kind=='twist':
                    last=[(j,tuple(B[(2*x)%5] for x in range(5)))]
                elif kind=='both':
                    last=[(j,B)]
                else:
                    last=d
                for l,D in last:
                    if i+j+k+l>limit:
                        break
                    sig=vector(A,B,C,D)
                    row=(A,B,C,D)
                    bit=hit_bit(row) if kind=='twist' else 0
                    output[sig[0]].setdefault(sig,{})[bit]=row
    return output


def match(totals,kind):
    goal=(2936,-516,172,172,172,172,172,172)
    budget=2936-sum(minimum(n,kind) for n in totals)
    if budget<0:
        return 0,0,None,None
    items=[records(n,kind,budget+minimum(n,kind)) for n in totals]
    count=hits=0
    witness=None
    lifted=None
    target=(1720-sum(totals)//2-859)%4
    assert target%2==0
    for i,j,k in product(*items[:3]):
        l=2936-i-j-k
        if l not in items[3]:
            continue
        count+=1
        a,b,c,d=sorted([v[w] for v,w in zip(items,(i,j,k,l))],key=len)
        left=defaultdict(list)
        for v,w in product(a,d):
            left[tuple(x+y for x,y in zip(v,w))].append((v,w))
        found=False
        for v,w in product(b,c):
            h=tuple(g-x-y for g,x,y in zip(goal,v,w))
            if h in left:
                found=True
                for q,r in left[h]:
                    tables=(a[q],b[v],c[w],d[r])
                    for bits in product(*tables):
                        candidate=tuple(tab[bit] for tab,bit in zip(tables,bits))
                        if witness is None:
                            witness=candidate
                        if kind=='twist' and 2*sum(bits)%4==target:
                            lifted=candidate
        hits+=int(found)
    return count,hits,witness,lifted


if __name__=='__main__':
    report=dict(groups=groups())
    assert 4*43*(9+1+9+1)>3440-4*12
    for kind in ['pure6','joint6','uniform','twist','both']:
        cases=[]
        for totals in profiles():
            count,hits,witness,lifted=match(totals,kind)
            if hits:
                print(kind,totals,hits,'passes mod 4:',lifted is not None,flush=True)
                assert kind=='twist' and lifted is None
            cases.append(dict(totals=totals,partitions=count,hits=hits,witness=witness,
                              after_mod4=lifted))
        print(kind,sum(r['partitions'] for r in cases),sum(r['hits'] for r in cases),flush=True)
        report[kind]=cases
        records.cache_clear()
    Path(__file__).with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
