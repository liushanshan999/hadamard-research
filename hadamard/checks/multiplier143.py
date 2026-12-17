"""Verify the order >=30 multiplier classification directly on units modulo 858."""
from collections import Counter
from itertools import combinations,product
from math import gcd
from pathlib import Path
import json


units=[x for x in range(858)if gcd(x,858)==1]


def subgroup(k):
    return [x for x in units if pow(x,k,858)==1]


def check(m):
    assert 1 in m and all(a*b%858 in m for a,b in product(m,repeat=2))
    if len(m)==48:
        assert len({x%13 for x in m if x%66==1})==12
        return 'pure13_order12'
    assert len({x%11 for x in m if x%78==1})%5==0
    involutions={(x%6==5,x%11==10,x%13==12)for x in m if x!=1 and x*x%858==1}
    if any(b and not c for a,b,c in involutions):
        return 'fixed_11_reflection'
    if len(m)%3==0:
        assert len({x%13 for x in m if x%66==1})%3==0
        if any(c and not a for a,b,c in involutions):
            return 'half13'
        if any(c and a for a,b,c in involutions):
            return 'joint6_13'
        assert len(m)==30 and involutions=={(True,False,False)}
        return 'remaining'
    assert len(m)==40
    assert any(x%6==5 and x%143==1 for x in m)
    assert len({x%13 for x in m if x%6==1})==4
    return 'quarter13'


def solve():
    p2=subgroup(4)
    assert len(units)==240 and len(p2)==16
    groups=[]
    for k in (2,4,8,16):
        for rest in combinations(p2[1:],k-1):
            g={1,*rest}
            if not all(a*b%858 in g for a,b in product(g,repeat=2)):
                continue
            for odd in (3,5,15):
                if odd*k<30:
                    continue
                m={a*b%858 for a,b in product(g,subgroup(odd))}
                assert len(m)==odd*k
                groups.append(dict(order=len(m),two_part=sorted(g),case=check(m)))
    assert sum(row['case']=='remaining'for row in groups)==1
    return dict(order_counts=Counter(row['order']for row in groups),
                case_counts=Counter(row['case']for row in groups),groups=groups)


if __name__=='__main__':
    result=solve()
    print(result['order_counts'],result['case_counts'])
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
