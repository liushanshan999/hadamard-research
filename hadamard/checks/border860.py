"""Exact necessary conditions for the four functions in the width-12 border."""
from functools import cache
from itertools import combinations_with_replacement, product
from math import gcd
import json
from pathlib import Path


def possible(values, count, target):
    base = min(values)
    if base*count > target:
        return False
    cap = target-base*count
    bits = 1
    for _ in range(count):
        previous = bits
        for v in values:
            bits |= previous << (v-base)
        bits &= (1 << (cap+1))-1
    return bool(bits >> cap)


def fiber(p, d):
    squares = sorted({(p-2*d*j)**2 for j in range((p-1)//d+1)})
    n, target = 3440//p, 3440-12*(p-1)
    return dict(prime=p, order=d, squares=squares, count=n, target=target,
                feasible=possible(squares, n, target))


def profile(n):
    # Translate the exceptional entry, if any, to zero.
    if n % 4 == 0:
        return (n//4,)*4
    t = 2*(n//8)+1
    return (n-3*t,t,t,t)


def profiles():
    return [r for r in combinations_with_replacement(range(0,60,2),4)
            if sum(x*x for x in r)==3452]


values = [14*i+j for i in range(-3,4) for j in (-1,1)]


@cache
def rows(s):
    result = []
    for a,b,c in product(values,repeat=3):
        if a+2*b+2*c!=s:
            continue
        cost=(a*a+2*b*b+2*c*c-5)//56
        if cost<=51:
            result.append((cost,(a,b,c,c,b)))
    return sorted(result)


def plus(i,j,group):
    return (i+j)%4 if group=='C4' else i^j


def corr(matrix, z, t, group):
    return sum(matrix[i][x]*matrix[plus(i,z,group)][(x+t)%5]
               for i in range(4) for x in range(5))


def signature(matrix,group):
    # The sum over all t is fixed by the prescribed row totals.
    return tuple(corr(matrix,z,t,group) for z in range(3 if group=='C4' else 4)
                 for t in range(2))


@cache
def signatures(n,group):
    choices = [rows(s) for s in profile(n)]
    signatures_by_cost = {}

    def extend(matrix,cost):
        if len(matrix)==4:
            v=signature(matrix,group)
            signatures_by_cost.setdefault(cost,set()).add(v)
            return
        for w,row in choices[len(matrix)]:
            if cost+w>51:
                break
            extend(matrix+[row],cost+w)

    extend([],0)
    return signatures_by_cost


def match(r,group):
    data = [signatures(n,group) for n in r]
    goal = (2936,-516)+(172,172)*(2 if group=='C4' else 3)
    checks=0
    survivors=0
    for costs in product(*data):
        if sum(costs)!=51:
            continue
        checks+=1
        a,b,c,d=sorted([t[k] for t,k in zip(data,costs)],key=len)
        sums={tuple(x+y for x,y in zip(v,w)) for v,w in product(a,d)}
        for v,w in product(b,c):
            if tuple(t-x-y for t,x,y in zip(goal,v,w)) in sums:
                survivors+=1
                break
    return checks,survivors


def index14():
    # If the involution on 43 links to multiplication by 2 on 5,
    # averaging over 43 makes every row constant on the four units of 5.
    @cache
    def contrasts(s,fixed):
        return [a-b for a in range(-43,44,2) for b in range(-43,44,2)
                if a+4*b==s and a*b%3 and (not fixed or a%12 in (5,7))
                and a*a+4*b*b<=2936]

    @cache
    def spectral(n):
        s,t,_,_=profile(n)
        return {((a+2*b+c)**2,(a-2*b+c)**2,(a-c)**2)
                for a,b,c in product(contrasts(s,True),contrasts(t,False),contrasts(t,True))
                if max(abs(a+c)+2*abs(b),abs(a-c))<=58}

    # Otherwise a pure order-6 subgroup acts on 43, and reflection
    # on 4 links to multiplication by 2 on 5.
    allowed=[a for a in range(-43,44,2) if a%12 in (5,7)]

    @cache
    def fixed_cost(s):
        return min((a*a+4*b*b for a,b in product(allowed,repeat=2) if a+4*b==s),
                   default=10**6)

    results=[]
    for r in profiles():
        a,b,c,d=sorted(map(spectral,r),key=len)
        left={tuple(x+y for x,y in zip(v,w)) for v,w in product(a,d)}
        right={tuple(3452-x-y for x,y in zip(v,w)) for v,w in product(b,c)}
        cost=sum(fixed_cost(profile(n)[0])+fixed_cost(profile(n)[2])+250 for n in r)
        assert cost>2936 and not left.intersection(right)
        results.append(dict(sums=r,fixed_lower_bound=cost if cost<10**6 else None,
                            frequency_matches=len(left.intersection(right))))
    return results


def solve():
    fibers=[fiber(p,d) for p in [5,43] for d in range(1,p) if (p-1)%d==0]
    lower=[]
    for i in range(1,24):
        if 336%i:
            continue
        blocked=[(f['prime'],f['order']) for f in fibers if not f['feasible']
                 and (f['prime']-1)//gcd(i,f['prime']-1)%f['order']==0]
        lower.append((i,blocked))
    assert [i for i,b in lower if not b]==[6,12,14]
    first=profiles()
    reduced=[r for r in first if all(s%14!=7 for n in r for s in profile(n))]
    assert (len(first),len(reduced))==(21,9)
    results={}
    for group in ['C4','V4']:
        cases=[]
        for r in reduced:
            tests,hits=match(r,group)
            assert not hits
            cases.append(dict(sums=r,cost_patterns=tests,matching_patterns=hits))
        results[group]=cases
    return dict(fibers=fibers,index_blockers=lower,raw_profiles=first,
                order7_and_even5=results,index14=index14())


if __name__=='__main__':
    data=solve()
    for group,rows_checked in data['order7_and_even5'].items():
        print(group,sum(c['cost_patterns'] for c in rows_checked),'cost patterns, 0 hits')
    print('index 14:',len(data['index14']),'profiles, 0 hits')
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
