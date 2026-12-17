"""Two quotient tests for the index-six border, with exact cyclotomic signs."""
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
import json


def corr(a,b,h):
    return sum(x*b[(i+h)%6] for i,x in enumerate(a))


@cache
def rotated(row):
    return [v for v in sorted(set(permutations(row))) if v==min(v[j:]+v[:j] for j in range(6))]


def options(p,s):
    q=143//p
    vs=[1,-1,q,-q,q-2,2-q]
    return [(a-(b+c)//2,(b-c)//2) for a,b,c in product(vs,repeat=3)
            if a+(p-1)//2*(b+c)==s]


def patterns():
    values=[s for s in range(-23,24,2) if all(options(p,s) for p in (11,13))]
    rows=[r for r in combinations_with_replacement(values,6)
          if sum(r)>=0 and sum(x*x for x in r)<=574 and 6*sum(x*x for x in r)-sum(r)**2<=100]
    for pool in combinations_with_replacement(rows,4):
        if sum(sum(r)**2 for r in pool)!=3452 or sum(x*x for r in pool for x in r)!=592:
            continue
        for order in product(*(rotated(r) for r in pool)):
            if all(sum(corr(r,r,h) for r in order)==572 for h in [1,2,3]):
                yield order


# Twice the cosine at the first six multiples of each frequency.
cosines=[(1,2,2,1),(1,1,-1,-1),(1,-1,-1,1),(1,-2,2,-1)]


def legal(sig,p):
    for k,v in enumerate(cosines):
        cap=3452-sum(a*b for a,b in zip(sig[:4],v))
        if cap<0:
            return False
        if p==13:
            square=13*sum(a*b for a,b in zip(sig[4:],v))**2
        else:
            square=0 if k in [0,3] else 33*(sig[4]+(-1)**(k+1)*sig[5])**2
        if cap*cap<square:
            return False
    return True


@cache
def signatures(a,p):
    out=set()
    for v in product(*(options(p,s) for s in a)):
        e=sum(x*x+p*y*y for x,y in v)
        if e>3452:
            continue
        x,y=zip(*v)
        key=(e,)+tuple(corr(x,x,h)+p*corr(y,y,h) for h in (1,2,3))
        if p==11:
            key+=tuple(corr(x,y,h)-corr(y,x,h) for h in (1,2))
        else:
            key+=tuple(corr(x,y,h)+corr(y,x,h) for h in range(4))
        if legal(key,p):
            out.add(key)
    return out


def check(order,p):
    a,b,c,d=sorted((signatures(row,p) for row in order),key=len)
    goal=(3452,)+(0,)*(5 if p==11 else 7)
    left={tuple(x+y for x,y in zip(v,w)) for v,w in product(a,d) if v[0]+w[0]<=3452}
    count=sum(tuple(g-x-y for g,x,y in zip(goal,v,w)) in left for v,w in product(b,c)
              if v[0]+w[0]<=3452)
    return dict(counts=list(map(len,[a,b,c,d])),matching_pairs=count)


def half_test():
    sums=[r for r in combinations_with_replacement(range(30),4) if sum(x*x for x in r)==863]
    assert len(sums)==21
    for d in (5,43):
        assert not any(all(x%(2*d) in (0,1,2*d-1) for x in r) for r in sums)
    return sums


if __name__=='__main__':
    cases=[]
    for order in patterns():
        hit={p:check(order,p) for p in [11,13]}
        print(len(cases),*(hit[p]['matching_pairs'] for p in hit),flush=True)
        cases.append(dict(order=order,channels=hit))
    assert len(cases)==19
    record=dict(order431_sums=half_test(),order143_cases=cases)
    Path(__file__).with_suffix('.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf8')
