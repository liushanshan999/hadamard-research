"""Exact divisibility bounds, binary fourth blocks and symmetric census."""
from hashlib import sha256
from math import comb, isqrt, prod
from pathlib import Path
from random import Random
import json
import numpy as np


def bound(p,m):
    r=p//2
    assert all(n>=2 and all(n%d for d in range(2,isqrt(n)+1)) for n in (r,p))
    assert 1<m<p
    num=prod(i**(2*i) for i in range(1,r+1))
    den=r**(r*r)*m**(r*(r-1))
    b=0
    while num*p**r<den:
        num*=p**r
        b+=1
    assert num<den<=num*p**r and b<r
    return dict(p=p,modulus=m,b=b,conditions=r-b,lhs_bits=num.bit_length(),rhs_bits=den.bit_length())


def corr(word,p,t):
    return p-2*(word^((word<<t | word>>(p-t)) & ((1<<p)-1))).bit_count()


def fourth(words,p):
    # Square-root in F_2[C_p], where squaring permutes the coefficient positions.
    d=1
    for i in range(p):
        for w in words:
            t=(2*i)%p
            d^=((w & (w<<t | w>>(p-t))).bit_count()%2)<<i
    if d&1:
        d^=(1<<p)-1
    return d


def binary(p,trials):
    rng=Random(p)
    for _ in range(trials):
        words=[rng.getrandbits(p) for _ in range(3)]
        d=fourth(words,p)
        assert d&1==0 and all((d>>i&1)==(d>>(p-i)&1) for i in range(1,p))
        assert all(sum(corr(w,p,t) for w in words+[d])%8==0 for t in range(1,p))
    return dict(length=p,trials=trials)


def verify_crt(p):
    r=p//2
    assert next(j for j in range(1,p) if pow(2,j,p)==1)==r and r%2
    full=(1<<p)-1
    residues={j*j%p for j in range(1,p)}
    e=full^sum(1<<t for t in residues)
    f=full^1^e
    def mul(u,v):
        w=0
        for i in range(p):
            if u>>i&1:
                w^=(v<<i | v>>(p-i))&full
        return w
    assert mul(e,e)==e and mul(f,f)==f and mul(e,f)==0
    assert full^sum(1<<(p-t) for t in residues)==f
    rng=Random(p+1)
    trials=[]
    for zero in (False,True):
        for _ in range(6):
            a=[1,0,0] if zero else [rng.getrandbits(p) for _ in range(3)]
            base=fourth(a,p)
            u=mul(e,rng.getrandbits(p))
            assert u!=0
            # Invert the chosen nonzero component by Euclidean division.
            def inv(x):
                v,w=x,1<<p|1
                c,d=1,0
                while v:
                    if v.bit_length()<w.bit_length():
                        v,w,c,d=w,v,d,c
                    j=v.bit_length()-w.bit_length()
                    v^=w<<j
                    c^=d<<j
                assert w==1 and d<=full and mul(x,d)==1
                return w,d
            # Adding the other two idempotents makes the input a unit.
            v=u^f^full
            g,k=inv(v)
            assert g==1 and mul(v,k)==1
            need=mul(mul(base,base),e)
            assert (need==0)==zero
            y=mul(k,need)
            x=u^sum(1<<((-t)%p) for t in range(p) if y>>t&1)
            assert mul(e,x)==u and all(sum(corr(w,p,t) for w in a+[x])%8==0 for t in range(1,p))
            trials.append(zero)
    return dict(p=p,order=r,zero_products=sum(trials),nonzero_products=len(trials)-sum(trials))


def census(p):
    r=p//2
    words=np.ones((1<<r,p),dtype=np.int64)
    ids=np.arange(len(words))
    for i in range(r):
        words[:,i+1]=words[:,-i-1]=1-2*((ids>>i)&1)
    ac=np.stack([(words*np.roll(words,t,axis=1)).sum(axis=1) for t in range(p)],axis=1)
    left,right=np.triu_indices(len(words))
    mask=len(words)-1
    parity=left^right
    combinations=comb(len(words)+3,4)
    results=[]
    exact=None
    for m in (0,2,4,8):
        x=ac[left]+ac[right]
        if not m:
            digits=(2*p-x[:,1:r+1])//4
            negative=p-digits
            bases=[p+1]*r
        else:
            count=bound(p,m)['conditions']
            powers=np.array([[pow(t,2*j,p) for j in range(count)] for t in range(p)])
            moment=(x@powers)%p
            congr=(2*p-x[:,1:r+1])//4%m
            digits=np.column_stack((congr,moment))
            negative=np.column_stack(((p-congr)%m,(-moment)%p))
            bases=[m]*r+[p]*count
        assert prod(bases)<2**63
        key=np.zeros(len(left),dtype=np.int64)
        opp=key.copy()
        for j,b in enumerate(bases):
            key=key*b+digits[:,j]
            opp=opp*b+negative[:,j]
        del x,digits,negative
        order=np.argsort(key)
        sorted_keys=key[order]
        lo=np.searchsorted(sorted_keys,opp)
        hi=np.searchsorted(sorted_keys,opp,side='right')
        hits=set()
        for i in np.flatnonzero(lo<hi):
            for j in order[lo[i]:hi[i]]:
                if right[i]>left[j]:
                    continue
                t=tuple(map(int,(left[i],right[i],left[j],right[j])))
                assert parity[i]^parity[j]==mask
                assert tuple(ac[list(t)].sum(axis=0))==(4*p,)+(0,)*(p-1)
                hits.add(t)
        if not m:
            exact=hits
        assert hits==exact and hits
        results.append(dict(modulus=m,inputs=combinations,unordered_pairs=len(left),hits=len(hits)))
    return dict(p=p,checks=results,indices=sorted(exact))


if __name__=='__main__':
    assert __debug__
    data=dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
              bounds=[bound(p,m) for p in (23,47,863) for m in (2,4,8)],
              binary=[binary(p,40) for p in (9,11,15,23,47,863)],
              crt=[verify_crt(p) for p in (23,47,863)],
              census=[census(p) for p in (11,23)])
    print(data['bounds'],data['census'])
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
