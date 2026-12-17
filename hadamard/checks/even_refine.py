"""Lift even Klein witnesses one additional bit, preserving signed totals."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import numpy as np

from even_lift import masks, normal
from walsh860 import compatible, pieces, read, reps, tables
from walsh_lift import effect, encode, recover, reduce_col, rev, verify


shift = np.array(reps)
lookup = (shift[:,None]-np.arange(43)) % 43


def mul(x,y):
    return (x[...,None,:]*y[...,lookup]).sum(axis=(-1,-3))


def residual(a,w):
    z = a+2*(w+rev(w))
    A = 4+mul(a,a)+4*mul(w,rev(w))
    C = 20+mul(z,z)
    return A,C


def decode(entry):
    sig = np.array([[1 if k=='+' else -1 for k in row] for row in entry['signs']])
    sig = sig.reshape(4,4,5,43)
    f = sig.sum(axis=1)//2
    a,w = ((sig[:,0]+sig[:,1]-sig[:,2]-sig[:,3])//2)[:,:2].transpose(1,0,2)
    return f,a,w


def parity(a,w,total):
    A,C = residual(a,w)
    delta = (w.sum(axis=1)-w[:,0])//2-total
    assert not np.any(A%16) and not np.any(C%16) and not np.any(delta%2)
    return encode(np.concatenate((A//16,C//16,delta//2)))


def decompose(w):
    singles,swaps,pairs = [],[],[]
    for i,r in product(range(4),pieces):
        x = [k for k in r if w[i,k]]
        y = [k for k in r if w[i,-k]]
        assert len(x)<=1 and len(y)<=1
        if x and x==y:
            pairs.append((i,r))
            continue
        if x and y:
            swaps.append((i,x[0],y[0]))
        for k in x+y:
            singles.append((i,k))
    return singles,swaps,pairs


def base_and_columns(a,w,total,structure):
    singles,swaps,pairs = structure
    base = abs(w)
    base[:,0] = w[:,0]
    for i,r in pairs:
        for k in r:
            base[i,k] = base[i,-k] = 0
        base[i,r[0]],base[i,-r[0]] = 2,-2
    target = parity(a,base,total)
    cols = []
    for i,k in singles:
        b = base.copy()
        b[i,k] *= -1
        b[i,-k] *= -1
        cols.append(parity(a,b,total)^target)
    for i,k,h in swaps:
        b = base.copy()
        b[i,k],b[i,-h] = 0,0
        b[i,-k],b[i,h] = 2,2
        cols.append(parity(a,b,total)^target)
    opts = []
    for i,r in pairs:
        line = []
        for k,eps in product(r,(-2,2)):
            b = base.copy()
            b[i,r[0]],b[i,-r[0]] = 0,0
            b[i,k],b[i,-k] = 2,eps
            line.append((parity(a,b,total)^target,k,eps))
        opts.append(line)
    return base,target,cols,opts


def eliminate(cols):
    pivots = {}
    kernel = [0]
    for j,c in enumerate(cols):
        w,m = reduce_col(pivots,c,1<<j)
        if w:
            pivots[w.bit_length()] = w,m
        else:
            kernel += [z^m for z in kernel]
    return pivots,kernel


def subsets(options,pivots):
    for option in product(*options):
        v = 0
        for z,_,_ in option:
            v ^= z
        yield normal(pivots,v),v,option


def solve_masks(pivots,kernel,opts,target):
    half = len(opts)//2
    table = {}
    for cls,v,option in subsets(opts[:half],pivots):
        table.setdefault(cls,[]).append((v,option))
    goal = normal(pivots,target)
    for cls,v,option in subsets(opts[half:],pivots):
        for u,first in table.get(cls^goal,()):
            rest,mask = reduce_col(pivots,target^u^v,0)
            assert not rest
            for h in kernel:
                yield mask^h,first+option


def realize(base,structure,mask,selection):
    singles,swaps,pairs = structure
    b = base.copy()
    for j,(i,k) in enumerate(singles):
        if mask>>j&1:
            b[i,k] *= -1
            b[i,-k] *= -1
    for j,(i,k,h) in enumerate(swaps,len(singles)):
        if mask>>j&1:
            b[i,k],b[i,-h],b[i,-k],b[i,h] = 0,0,b[i,k],b[i,-h]
    for (i,r),(_,k,eps) in zip(pairs,selection):
        b[i,r[0]],b[i,-r[0]] = 0,0
        b[i,k],b[i,-k] = 2,eps
    return b


def fixed_obstruction(a,w):
    total = (w.sum(axis=1)-w[:,0])//2
    target = parity(a,w,total) & ((1<<42)-1)
    cols = []
    for i,k in zip(*np.nonzero(w[:,1:])):
        b = w.copy()
        b[i,k+1] *= -1
        cols.append((parity(a,b,total) & ((1<<42)-1))^target)
    pivots,_ = eliminate(cols)
    assert normal(pivots,target)
    return len(pivots)


def new_supports(entry,minimum=9,maximum=11):
    f,a,w = decode(entry)
    rows = read('even215.json')['results'][entry['projection']]['rows']
    params = [compatible(v,r,t) for v,r,t in zip(f.tolist(),rows,tables[entry['table']])]
    x,y = f[:,0],f[:,1]
    base,paired,single,pivots,kernel,_ = masks(x,y,params)
    target = effect(x,y,(base-y)//2)^effect(x,y,(w-y)//2)
    kern = np.array([0],dtype=np.int64)
    for z in kernel:
        kern = np.concatenate((kern,kern^z))
    digits = np.arange(len(paired))*2
    for seq in product((0,1,2),repeat=len(single)):
        v = target
        for (_,_,cols),k in zip(single,seq):
            v ^= cols[k]
        rest,mask = reduce_col(pivots,v,0)
        if rest:
            continue
        codes = ((kern^mask)[:,None]>>digits)&3
        d = (codes==0).sum(axis=1)
        for line in codes[(d>=minimum)&(d<=maximum)]:
            b = np.zeros_like(w)
            b[:,0] = w[:,0]
            for (i,free,_),k in zip(single,seq):
                b[i,free[0][(k-1)%3]] = 2
            for (i,free,_),code in zip(paired,line):
                k,h = ((0,0),(0,2),(1,2),(0,1))[code]
                b[i,free[0][k]] = b[i,free[1][h]] = 2
            yield b


def vector_masks(pivots,kernel,opts,target):
    def half(lines):
        codes = np.array([0],dtype=np.int64)
        norms = np.array([0],dtype=np.int64)
        for line in lines:
            v = np.array([x for x,_,_ in line],dtype=np.int64)
            n = np.array([normal(pivots,int(x)) for x in v],dtype=np.int64)
            codes = (codes[:,None]^v).ravel()
            norms = (norms[:,None]^n).ravel()
        return codes,norms
    m = len(opts)//2
    p,h = half(opts[:m])
    q,k = half(opts[m:])
    order = np.argsort(h)
    sk = k^normal(pivots,target)
    lo = np.searchsorted(h[order],sk)
    hi = np.searchsorted(h[order],sk,side='right')
    n = hi-lo
    if not n.sum():
        return
    j = np.repeat(np.arange(len(k)),n)
    i = order[np.arange(len(j))+(hi-n.cumsum())[j]]
    val = p[i]^q[j]^target
    mask = np.zeros(len(j),dtype=np.int64)
    for k in sorted(pivots,reverse=True):
        v,t = pivots[k]
        flag = -(val>>(k-1)&1)
        mask ^= flag&t
        val ^= flag&v
    assert not np.any(val)
    code = i*(6**(len(opts)-m))+j
    seq = (code[:,None]//(6**np.arange(len(opts)-1,-1,-1)))%6
    for v in kernel:
        yield mask^v,seq


def exact_count(A,B):
    def counts(v):
        x = v.reshape(len(v),7,3)
        t = x.sum(axis=2)
        return 3*((t==0).sum(axis=1)+(t[:,:,None]==2*x).sum(axis=(1,2)))
    return 20+2*counts(A)+8*counts(B)


def lift_search(a,w,total,structure):
    singles,swaps,pairs = structure
    weights = np.array([a[i,k] for i,k in singles])
    const = 4+(2*a[:,0]*w[:,0]+3*w[:,0]**2).sum()
    assert const%4==0
    offset = int(const//4)+len(singles)-2*len(pairs)
    if np.abs(weights).sum()<offset:
        return
    base,target,cols,opts = base_and_columns(a,w,total,structure)
    pivots,kernel = eliminate(cols)
    lower = []
    for i,r in pairs:
        lower.append([0 if j%2==0 else 8-2*abs(int(a[i,r[j//2]])) for j in range(6)])
    for v,seq in vector_masks(pivots,kernel,opts,target):
        eps = 1-2*((v[:,None]>>np.arange(len(singles)))&1)
        demand = offset+eps@weights+np.array(lower)[np.arange(len(pairs)),seq].sum(axis=1)
        for j in np.flatnonzero(demand<=0):
            sel = [o[t] for o,t in zip(opts,seq[j])]
            b = realize(base,structure,int(v[j]),sel)
            assert not parity(a,b,total)
            flips = [k for k,(_,_,sign) in enumerate(sel) if sign>0]
            for signs in product((-1,1),repeat=len(flips)):
                for k,sign in zip(flips,signs):
                    i = pairs[k][0]
                    pos = sel[k][1]
                    b[i,pos] = b[i,-pos] = 2*sign
                if np.any(b.sum(axis=1)-b[:,0]!=2*total):
                    continue
                if (b*(2*a+b+2*rev(b))).sum()!=-4:
                    continue
                free = [(i,pos) for (i,_),(_,pos,sign) in zip(pairs,sel) if sign<0]
                choices = 1-2*((np.arange(1<<len(free))[:,None]>>np.arange(len(free)))&1)
                rows = np.broadcast_to(b,(len(choices),4,43)).copy()
                for k,(i,pos) in enumerate(free):
                    rows[:,i,pos] = 2*choices[:,k]
                    rows[:,i,-pos] = -2*choices[:,k]
                A,C = residual(a,rows)
                assert not np.any(A%32) and not np.any(C%32)
                B = (C-A)//4
                cost = (A*A+4*B*B).sum(axis=1)
                hits = exact_count(A,B)
                idx = int(np.argmin(cost))
                top = int(np.argmax(10000000*hits-cost))
                yield ((int(cost[j]),int(hits[j]),rows[j]) for j in (idx,top)),len(rows)


def scan(entry,minimum=10,maximum=11,limit=100):
    f,a,w = decode(entry)
    total = (w.sum(axis=1)-w[:,0])//2
    best = fastest = None
    count = 0
    for j,b in enumerate(new_supports(entry,minimum,maximum)):
        for pair,n in lift_search(a,b,total,decompose(b)):
            count += n
            short,top = pair
            if best is None or short[0]<best[0]:
                best = short+(j,)
            if fastest is None or (top[1],-top[0])>(fastest[1],-fastest[0]):
                fastest = top+(j,)
        if j+1==limit:
            break
    def certificate(result):
        score,hits,v,k = result
        sig = recover(f,a,v,tables[entry['table']])
        hist = verify(sig)
        assert sum(t*t*z for t,z in hist.items())==24*score
        assert hist[0]==hits
        assert np.array_equal(sig.sum(axis=1),2*f)
        for l,h in product(range(4),range(5)):
            val = (sig*np.roll(sig[:,np.arange(4)^l],h,axis=2)).sum()
            assert val==3452*(l==h==0)-16*(l==0)+4
        return dict(score=score,hits=hits,index=k,histogram=sorted(hist.items()),
                    signs=[''.join('+' if v>0 else '-' for v in r.ravel()) for r in sig])
    print('scan',entry['table'],j+1,count,best[:2] if best else None,
          fastest[:2] if fastest else None,flush=True)
    if best is not None:
        return dict(minimum=minimum,maximum=maximum,limit=limit,count=count,
                    energy=certificate(best),exact=certificate(fastest))


def solve(entry):
    f,a,w = decode(entry)
    total = (w.sum(axis=1)-w[:,0])//2
    structure = decompose(w)
    base,target,cols,opts = base_and_columns(a,w,total,structure)
    pivots,kernel = eliminate(cols)
    q = len(opts)
    stats = Counter()
    fixed_rank = fixed_obstruction(a,w)
    choices = 1-2*((np.arange(1<<q)[:,None]>>np.arange(q))&1)
    best = None
    for mask,sel in solve_masks(pivots,kernel,opts,target):
        stats['linear'] += 1
        b = realize(base,structure,mask,sel)
        assert not parity(a,b,total)
        need = 2*total-b.sum(axis=1)+b[:,0]
        weights = np.zeros((q,4),dtype=np.int64)
        for j,((i,_),(_,k,eps)) in enumerate(zip(structure[2],sel)):
            weights[j,i] = 2+eps
        viable = choices[np.all((choices-1)@weights==need,axis=1)]
        if not len(viable):
            continue
        stats['balanced']+=len(viable)
        rows = np.broadcast_to(b,(len(viable),4,43)).copy()
        for j,((i,_),(_,k,eps)) in enumerate(zip(structure[2],sel)):
            rows[:,i,k] *= viable[:,j]
            rows[:,i,-k] *= viable[:,j]
        center = (rows*(2*a+rows+2*rev(rows))).sum(axis=(1,2))
        rows = rows[center==-4]
        stats['center']+=len(rows)
        if not len(rows):
            continue
        A,C = residual(a,rows)
        assert not np.any(A%32) and not np.any(C%32)
        B = (C-A)//4
        score = (A*A+4*B*B).sum(axis=1)
        j = int(np.argmin(score))
        if best is None or score[j]<best[0]:
            best = int(score[j]),rows[j]
    result = dict(table=entry['table'],fixed_rank=fixed_rank,structure=list(map(len,structure)),
                  rank=len(pivots),counts=stats)
    if best:
        score,b = best
        sig = recover(f,a,b,tables[entry['table']])
        hist = verify(sig)
        assert sum(k*k*v for k,v in hist.items())==24*score
        result.update(score=score,histogram=sorted(hist.items()),
                      signs=[''.join('+' if v>0 else '-' for v in r.ravel()) for r in sig])
    print(entry['table'],result['structure'],len(pivots),stats,
          (best[0],hist[0]) if best else None,flush=True)
    lo,hi,n = {0:(10,11,450),3:(9,11,200),4:(10,11,450),
               8:(11,11,250)}.get(entry['table'],(10,11,150))
    result['scan'] = scan(entry,lo,hi,n)
    assert result['scan']
    return result


def specification(entry):
    f,a,w = decode(entry)
    rows = read('even215.json')['results'][entry['projection']]['rows']
    params = [compatible(v,r,t) for v,r,t in zip(f.tolist(),rows,tables[entry['table']])]
    x,y = f[:,0],f[:,1]
    base,paired,single,_,_,_ = masks(x,y,params)
    target = effect(x,y,(base-y)//2)^effect(x,y,(w-y)//2)
    out = [str(entry['table'])]
    for r,v in zip(a,w):
        out.append(' '.join(map(str,[*r,v[0],(v.sum()-v[0])//2])))
    out.append(f'{len(single)} {len(paired)} {target}')
    for i,free,cols in single+paired:
        k = free[0][0]
        index = i*21+reps.index(k if k in reps else 43-k)
        out.append(' '.join(map(str,[index,*cols])))
    return '1\n'+'\n'.join(out)+'\n'


def full_search(entry,record,program,reverse=False):
    src = specification(entry)
    command = [program]+(['reverse'] if reverse else [])
    output = subprocess.run(command,input=src,text=True,capture_output=True,check=True)
    header,*words = output.stdout.splitlines()
    index,total,budgeted,n,hits = map(int,header.split())
    assert index==entry['table'] and n==len(words)==len(set(words))
    f,a,w = decode(entry)
    t = np.zeros((n,4,43),dtype=np.int64)
    t[:,:,0] = w[:,0]
    digits = np.frombuffer(''.join(words).encode('ascii'),dtype=np.uint8).astype(np.int64)
    t[:,:,shift] = t[:,:,-shift] = digits.reshape(n,4,21)-ord('2')
    assert np.all(t.sum(axis=2)==w.sum(axis=1))
    assert np.all(abs(t)<=2)
    for i,r in product(range(4),pieces):
        free = int(f[i,1,r[0]]==0)+int(f[i,1,-r[0]]==0)
        norm = abs(t[:,i,r]).sum(axis=1)
        assert np.all((norm<=free)&(norm%2==free%2))
    z = a+4*t
    err = np.stack([20+(z*np.roll(z,k,axis=2)).sum(axis=(1,2))-863*(k==0)
                    for k in range(43)],axis=1)
    assert not np.any(err[:,0]) and not np.any(err%32)
    assert int(np.all(err%64==0,axis=1).sum())==hits
    # A at nonzero z equals sum a*a + 8 sum c*t modulo 16.
    assert not np.any((4+mul(a,a)+8*(w[:,0,None]*t[:,:,shift]).sum(axis=1))%16)
    for key in ('energy','exact'):
        ff,aa,v = decode(record['scan'][key])
        assert np.array_equal(a,aa) and np.array_equal(f,ff)
        assert np.any(np.all(2*t==v+rev(v),axis=(1,2)))
    result = dict(table=index,parities=total,within_budget=budgeted,
                  mod32=n,mod64=hits,exact=int(np.all(err==0,axis=1).sum()),
                  min_bad_mod64=int(np.min(np.count_nonzero(err[:,shift]%64,axis=1))),
                  min_squared=int(np.min((err[:,shift]**2).sum(axis=1))),
                  input_sha256=sha256(src.encode('ascii')).hexdigest(),
                  mod32_sha256=sha256(''.join(sorted(words)).encode('ascii')).hexdigest())
    print(header,result['min_squared'],flush=True)
    return result


def exhaustive(program):
    entries = read('even_lift.json')['results']
    old = read('even_refine.json')['results']
    results = [full_search(e,r,program) for e,r in zip(entries,old)]
    assert sorted(x['table'] for x in results)==list(range(11))
    inputs = {s:sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
              for s in ('cycle860.json','even215.json','even_lift.json',
                        'even_lift.py','walsh860.py','walsh_lift.py',
                        'even_refine.py','even_refine.cpp','even_refine.json')}
    data = dict(inputs=inputs,results=results)
    Path(__file__).with_suffix('.full.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')


if __name__=='__main__':
    assert __debug__
    if len(sys.argv)>1:
        exhaustive(sys.argv[1])
        sys.exit(0)
    results = [solve(r) for r in read('even_lift.json')['results']]
    inputs = {s:sha256(Path(__file__).with_name(s).read_bytes()).hexdigest()
              for s in ('cycle860.json','even215.json','even_lift.json',
                        'even_lift.py','walsh860.py','walsh_lift.py')}
    data = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
                inputs=inputs,results=results)
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
