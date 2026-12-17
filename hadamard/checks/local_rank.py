"""Check the integer interpolation lemma over ALL odd characteristics at small P.

For an integer matrix with d columns the gcd of its d-row minors is divisible
by l iff column rank drops modulo l. Once this gcd has no odd divisor we stop.
Translation and dilation preserve the test, so we need only sets containing
0 and 1 (and singletons up to translation).
"""
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import json


def det(rows):
    m = [list(row) for row in rows]
    sign = prev = 1
    for i in range(len(m)-1):
        k = next((j for j in range(i,len(m)) if m[j][i]), None)
        if k is None:
            return 0
        if k != i:
            m[k], m[i] = m[i], m[k]
            sign = -sign
        pivot = m[i][i]
        for j in range(i+1,len(m)):
            for b in range(i+1,len(m)):
                v = m[j][b]*pivot - m[j][i]*m[i][b]
                assert v % prev == 0
                m[j][b] = v // prev
        prev = pivot
    return sign*m[-1][-1]


def odd_divisor(p, A):
    squares = {i*i%p for i in range(1,p)}
    m = [(1, *(1 if (x-y)%p in squares else -1 for y in A))
         for x in range(p) if x not in A]
    # Prefer nonsingular near-diagonal minors before enumerating the rest.
    rank = len(A)+1
    idx = list(range(len(m)))
    common = trials = 0
    for i in range(len(m)):
        rot = (idx[i:]+idx[:i])[:rank]
        common = gcd(common,det([m[j] for j in rot]))
        trials += 1
        if common and common & (common-1)==0:
            return 1,trials
    for sub in combinations(m,rank):
        common = gcd(common,det(sub))
        trials += 1
        if common and common & (common-1)==0:
            return 1,trials
    return (common//(common & -common) if common else 0),trials


def check():
    records=[]
    for p in (5,13,17,29,37,41,53,61,73,89,97,101,113):
        assert p%4 == 1 and all(p%i for i in range(2,isqrt(p)+1))
        for a in range(1,min(isqrt(p), 6 if p<=41 else 4)+1):
            trials=cases=0
            examples = [(0,)] if a==1 else ((0,1,*s) for s in combinations(range(2,p),a-2))
            for subset in examples:
                bad, n = odd_divisor(p, subset)
                assert bad==1, (p,subset,bad)
                trials += n
                cases += 1
            records.append(dict(p=p,a=a,normalizedSets=cases,minors=trials))
    # An odd-minor obstruction just outside the range: ensure the diagnostic
    # can detect it, and do not extrapolate the lemma without proof.
    witness=next(((13,[0,1,*s],d) for s in combinations(range(2,13),2)
                  if (d:=odd_divisor(13,(0,1,*s))[0])!=1),None)
    report=dict(method="Bareiss, gcd of maximal minors, all odd characteristics",
                testedSets=sum(x['normalizedSets'] for x in records),
                testedMinors=sum(x['minors'] for x in records), outsideRange=witness,
                rankFailures=0,records=records)
    Path(__file__).with_name('local_rank.json').write_text(json.dumps(report,indent=2)+'\n')
    print({k:v for k,v in report.items() if k!='records'})


if __name__ == '__main__':
    check()
