"""Order-three invariant fiber sums for the 32-point quotient."""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, islice, product
from math import isqrt,prod
from random import Random
from pathlib import Path
import json
import numpy as np

from walsh32 import walsh, odd_classes


slots = [0,1,2,1,3,2,2,4,4,1,3,4,3]
fiber = {}
for w in product((-1,1),repeat=5):
    line = tuple(w[k] for k in slots)
    assert all(line[3*z%13]==t for z,t in enumerate(line))
    fiber.setdefault(sum(line),[]).append(line)


def tables():
    seen = set()
    for z in [(0,0),(1,0),(0,1),(1,1)]:
        for _,s in odd_classes(*z):
            base = (s.sum(axis=1)==29).astype(int)
            if (s[:,4:]==base[:,None]).all():
                rows = tuple(sorted((int(r.sum()==29),tuple(map(int,r[:4]))) for r in s))
                if rows not in seen:
                    seen.add(rows)
                    yield rows


def even_rows():
    for a in range(4):
        yield (0,tuple(2*int(j==a) for j in range(4)))
        yield (0,tuple(1-2*int(j==a) for j in range(4)))


def expand(row):
    b,v = row
    return np.array(v+(b,)*28,dtype=np.int64)


def verify(s,d):
    assert np.array_equal(((s@walsh)**2).sum(axis=0),[863]+[31]*31)
    assert np.all(((d@walsh)**2).sum(axis=0)==863)
    assert all(int(u) in fiber for v in (s+d,s-d) for u in v.ravel())
    raw = np.stack((s+d,s-d),axis=2)
    for k,j in product(range(32),range(2)):
        h = int((raw*raw[:,np.arange(32)^k,:][:,:,np.arange(2)^j]).sum())
        assert h==3452*(k==j==0)-1664*(k==0)+52
    return raw


def norms(value=863):
    vals = list(product(range(-27,30,4),range(-27,30,4),
                        range(-27,30,4),range(-26,30,4)))
    a = np.array(vals)
    n = a[(a*a).sum(axis=1)==value]
    return n


def entries():
    # A restricted family: Walsh characters along each of seven 4-point rows.
    b,n = norms(671),norms()
    x,y = np.indices((len(n),len(n))).reshape(2,-1)
    a = norms(719)
    for sg in product((-1,1),repeat=3):
        u = np.array([sg[0],sg[0],0,sg[1]])
        v = np.array([1,1,0,sg[2]])
        rest = np.column_stack([np.tile(u[:,None],12),v[:,None]*np.tile(walsh[1,:4],4)
                                 *np.repeat([-1,1,1,1],4)])
        for h,g in product(a[a@u==-12],b[b@v==0]):
            z = np.stack([np.broadcast_to(h,n[x].shape),np.broadcast_to(g,n[y].shape),n[x],n[y]],axis=2)
            raw = z@walsh[:4,:4]//4
            good = (np.abs(raw)<=13).all(axis=(1,2))
            yield raw[good],rest


@cache
def possible(row):
    s = expand(row)[:4]
    return tuple(tuple(d for d in range(-13,14) if t+d in fiber and t-d in fiber) for t in s)


def find():
    def shifted(row,i):
        b,v = row
        return b,tuple(v[j^i] for j in range(4))
    tables3 = set(tuple(shifted(r,i) for r,i in zip(t,shift)) for t in tables()
                  for shift in product(range(4),repeat=3))
    tables4 = list(even_rows())
    def build(rows):
        keys = np.zeros((4,27),dtype=object)
        for j,r in enumerate(rows):
            for i,choices in enumerate(possible(r)):
                keys[i,np.array(choices)+13] |= 1<<j
        return keys
    row_tables = [sorted({r[i] for r in tables3}) for i in range(3)]+[tables4]
    keys = [build(r) for r in row_tables]
    def unpack(x,rows):
        x = int(x)
        while x:
            yield rows[(x&-x).bit_length()-1]
            x &= x-1
    def center(q):
        return (((((q+1)%3-1)@walsh)**2).sum(axis=0))
    for data,rest in entries():
        masks = np.stack([np.bitwise_and.reduce(row[np.arange(4),data[:,i,:]+13],axis=1)
                          for i,row in enumerate(keys)],axis=1)
        for l in np.flatnonzero(np.all(masks!=0,axis=1)):
            base = data[l]
            opts = [unpack(x,row) for x,row in zip(masks[l],row_tables)]
            for tab in product(*opts):
                if tab[:3] not in tables3:
                    continue
                s = np.stack([expand(r) for r in tab])
                d = np.column_stack((base,rest))
                if np.any(center(s)>[863]+[799]*31) or np.any(center(d)>863):
                    continue
                verify(s,d)
                yield s,d


@cache
def digits(total,center,cap,parity,mod=2):
    a = (total-center)//3
    assert center+3*a==total
    out = []
    b = isqrt(cap)
    for tri in product(range(-b,b+1),repeat=3):
        x = tri+(a-sum(tri),)
        if parity is not None and tuple(t%mod for t in x)!=parity:
            continue
        h = sum(t*t for t in x)
        if h>cap:
            continue
        f = (center,)+x
        r = [f[j] for j in slots]
        l = sum(t*r[i-1] for i,t in enumerate(r))
        out.append((h,l,x))
    return out


def small_proj(s,caps,parity=None,t=0,mod=2,off=0):
    centers = (((s+1)%3-1)@walsh[t]).tolist()
    totals = (s@walsh[t]).tolist()
    budget = (863+off-sum(x*x for x in centers))//3
    assert (budget*3+sum(x*x for x in centers))==863+off
    p = [None]*4 if parity is None else parity
    a,b,c,d = [digits(x,y,k,m,mod) for x,y,k,m in zip(totals,centers,caps,p)]
    seen = {}
    for x,y in product(a,b):
        if x[0]+y[0]<=budget:
            seen.setdefault((x[0]+y[0],x[1]+y[1]),[]).append((x[2],y[2]))
    for z,w in product(c,d):
        for u,v in seen.get((budget-z[0]-w[0],off-z[1]-w[1]),()):
            raw = np.column_stack((centers,np.array([u,v,z[2],w[2]])))
            yield raw


def assign(t,vals):
    left = (len(t)+vals[1:])//2
    assert np.all((len(t)+vals[1:])%2==0)
    block = np.full((len(t),5),-1,dtype=np.int64)
    block[:,0] = (t+1)%3-1
    assert block[:,0].sum()==vals[0]
    sizes = 2+(t-block[:,0])//6
    for i in np.argsort(-sizes):
        cols = np.argsort(-left)[:sizes[i]]
        block[i,cols+1] = 1
        left[cols] -= 1
    if np.any(left):
        return None
    assert np.array_equal(block[:,slots].sum(axis=1),t)
    return block


def lift(s,d):
    raw = verify(s,d)
    seen = set()
    for x in small_proj(s,[18,18,18,18]):
        p = tuple(tuple(map(int,r%2)) for r in x[:,1:])
        if p in seen:
            continue
        seen.add(p)
        for y in small_proj(d,[50,50,50,50],p):
            proj = np.stack((x+y,x-y),axis=1)
            sign = np.empty((4,32,2,5),dtype=np.int64)
            for i,j in product(range(4),range(2)):
                block = assign(raw[i,:,j],proj[i,j])
                if block is None:
                    break
                sign[i,:,j,:] = block
            else:
                return x,y,sign
    return None


def residue(x,m):
    return tuple(tuple(map(int,r%m)) for r in x[:,1:])


def realize(raw,u,v,ts):
    m = len(ts)
    totals = np.stack((u+v,u-v),axis=2)
    h = np.einsum('tx,tijz->xijz',walsh[ts],totals)
    assert not np.any(h%m)
    sign = np.empty((4,32,2,5),dtype=np.int64)
    seen = set()
    for k in range(32):
        if k in seen:
            continue
        ids = np.all(walsh[ts]==walsh[ts,k,None],axis=0)
        seen.update(np.flatnonzero(ids))
        assert ids.sum()==32//m
        if np.any(abs(h[k])>32):
            return None
        for i,j in product(range(4),range(2)):
            block = assign(raw[i,ids,j],h[k,i,j]//m)
            if block is None:
                return None
            sign[i,ids,j,:] = block
    return sign


def join_proj(s,d,x,y,t,rng):
    rows = list(islice(small_proj(s,[110]*4,residue(x,2),t,2,-64),5000))
    rng.shuffle(rows)
    for u in rows:
        key = residue(u+y-x,4)
        vals = list(small_proj(d,[110]*4,key,t,4,0))
        rng.shuffle(vals)
        for v in vals[:2]:
            yield u,v


def refine4(s,d,x,y):
    raw = verify(s,d)
    rng = Random(863)
    for i,(a,b) in enumerate(join_proj(s,d,x,y,1,rng)):
        if i>=40:
            break
        for j,(c,e) in enumerate(join_proj(s,d,x,y,2,rng)):
            if j>=80:
                break
            z = a+c-x
            w = b+e-y
            opts = {}
            for f in small_proj(s,[120]*4,residue(z,4),3,4,-64):
                opts.setdefault(residue(f-z,8),[]).append(f)
            for g in small_proj(d,[120]*4,residue(w,4),3,4,0):
                for f in opts.get(residue(g-w,8),()):
                    u,v = np.stack((x,a,c,f)),np.stack((y,b,e,g))
                    sign = realize(raw,u,v,[0,1,2,3])
                    if sign is not None:
                        return u,v,sign
        print('outer',i,flush=True)


def adjacent(s,d,u,v,a,b,j,cap,t=4):
    z = u[j]+a-u[0]
    w = v[j]+b-v[0]
    opts = {}
    for f in small_proj(s,[cap]*4,residue(z,4),t+j,4,-64):
        opts.setdefault(residue(f-z,8),[]).append(f)
    for g in small_proj(d,[cap]*4,residue(w,4),t+j,4,0):
        for f in opts.get(residue(g-w,8),()):
            yield f,g


def key8(r,t):
    # The fourth entry follows from the sum on a 13-point fiber.
    q = (r-t)//4
    p = (q[:,0]-q[:,1])//2
    assert not np.any((r-t)%4) and not np.any((q[:,0]-q[:,1])%2)
    return (np.stack([q[:,0],p],axis=1)[:,:, :,1:4].reshape(len(r),24)%2)@(1<<np.arange(24))


def triple_match(a,b,c):
    ii = np.argsort(c)
    cs = c[ii]
    for k in range(0,len(a),256):
        h = (a[k:k+256,None]^b).ravel()
        ix = np.searchsorted(cs,h)
        good = np.flatnonzero(h==cs[np.minimum(ix,len(c)-1)])
        while len(good):
            p,q = np.divmod(good,len(b))
            yield p+k,q,ii[ix[good]]
            ix[good] += 1
            good = good[h[good]==cs[np.minimum(ix[good],len(c)-1)]]
            good = good[ix[good]<len(c)]


def refine8(s,d,u,v,limit=10,cap=100):
    raw = verify(s,d)
    base = np.stack((u,v),axis=1)
    rng = Random(3452)
    for nr,(a,b) in enumerate(islice(join_proj(s,d,u[0],v[0],4,rng),limit)):
        start = np.stack((a,b))
        pools = [np.array(list(adjacent(s,d,u,v,a,b,j,cap))) for j in (1,2,3)]
        if not all(map(len,pools)):
            continue
        keys = [key8(r,base[i]+start-base[0]) for i,r in enumerate(pools,1)]
        hist = Counter()
        for p,q,r in triple_match(*keys):
            extra = np.stack((np.broadcast_to(start,pools[0][p].shape),pools[0][p],pools[1][q],
                              pools[2][r]),axis=1)
            hist['joined'] += len(p)
            target = np.einsum('ntbij,tx->nxbij',extra,walsh[:4,:4])
            original = np.einsum('tbij,tx->xbij',base,walsh[:4,:4])
            cost = np.abs(original[:,0,:,1:]+original[:,1,:,1:]) + np.abs(target[:,:,0,:,1:]+target[:,:,1,:,1:])
            cost2 = np.abs(original[:,0,:,1:]-original[:,1,:,1:]) + np.abs(target[:,:,0,:,1:]-target[:,:,1,:,1:])
            over = np.maximum(cost,cost2).max(axis=(1,2,3))
            hist['bounded'] += int((over<=32).sum())
            for h in np.flatnonzero(over<=32):
                comb = np.concatenate((base,extra[h]))
                sign = realize(raw,comb[:,0],comb[:,1],list(range(8)))
                if sign is not None:
                    return comb[:,0],comb[:,1],sign
        print(nr,list(map(len,pools)),hist,flush=True)


def choices4(raw,z):
    comp = z.reshape(4,4,8,2,5).sum(axis=1)
    opts = {}
    for i,j,b in product(range(4),range(8),range(2)):
        base = np.array(list(product(*(fiber[k] for k in raw[i,j::8,b]))))[:,:,[0,1,2,4,7]]
        good = base[(base.sum(axis=1)==comp[i,j,b]).all(axis=1)]
        p = (good[:,0]+good[:,2]-good[:,1]-good[:,3])//2
        opts[i,j,b] = {tuple(a):s for a,s in zip(p,good)}
    return opts


def merge_opts(opts):
    all_keys = {}
    for i,j,b in product(range(4),range(4),range(2)):
        pairs = {}
        for (x,u),(y,v) in product(opts[i,j,b].items(),opts[i,j+4,b].items()):
            val = tuple(a+c for a,c in zip(x,y))
            pairs.setdefault(val,[]).append((u,v))
        all_keys[i,j,b] = pairs
    return all_keys


def packed(values):
    return ((values[...,1:4]+8)@np.array([1,17,17*17]))


def merge_second(s,d,u,v,z,limit=15,cap=125):
    raw = verify(s,d)
    patterns = merge_opts(choices4(raw,z))
    lookup = np.zeros((4,4,2,17**3),dtype=bool)
    for index,options in patterns.items():
        lookup[index][packed(np.array(list(options)))] = True
    base = np.stack((u[:4],v[:4]),axis=1)
    rng = Random(8787)
    for nr,(a,b) in enumerate(islice(join_proj(s,d,u[0],v[0],8,rng),limit)):
        start = np.stack((a,b))
        pools = [np.array(list(adjacent(s,d,u,v,a,b,j,cap,8))) for j in (1,2,3)]
        if not all(map(len,pools)):
            continue
        keys = [key8(r,base[i]+start-base[0]) for i,r in enumerate(pools,1)]
        best = 0
        for p,q,r in triple_match(*keys):
            extra = np.stack((np.broadcast_to(start,pools[0][p].shape),pools[0][p],pools[1][q],
                              pools[2][r]),axis=1)
            target = np.einsum('ntbij,tx,ba->nixaj',extra,walsh[:4,:4],walsh[:2,:2])
            assert not np.any(target%8)
            wanted = target//8
            k = packed(wanted)
            good = (abs(wanted)<=8).all(axis=(1,2,3,4))
            k[~good] = 0
            ii,jj,bb = np.indices((4,4,2))
            scores = lookup[ii,jj,bb,k].sum(axis=(1,2,3))
            best = max(best,int(scores.max()))
            for h in np.flatnonzero((scores==32)&good):
                w = np.empty_like(z)
                for index,options in patterns.items():
                    i,j,b = index
                    first,second = options[tuple(wanted[h][index])][0]
                    w[i,j::8,b] = first
                    w[i,j+4::8,b] = second
                return w
        print(nr,best,flush=True)


def paired_filter(patterns,start,pool,j):
    # In each of the two Walsh levels, (F_8 +/- F_{8+j})/4 is a
    # prescribed sum of two cells among the four unresolved coordinates.
    vals = np.einsum('nbik,ba->niak',pool,walsh[:2,:2])
    total = np.einsum('bik,ba->iak',start,walsh[:2,:2])
    keep = np.ones(len(pool),dtype=bool)
    for sign in (-1,1):
        x,y = np.flatnonzero(walsh[j,:4]==sign)
        line = total + sign*vals
        assert not np.any(line%4)
        line //= 4
        for i,b in product(range(4),range(2)):
            u,v = (np.array(list(patterns[i,r,b])) for r in (x,y))
            pairs = (u[:,None,:]+v).reshape(-1,5)
            assert np.all(pairs[:,0]==line[0,i,b,0])
            assert np.all(pairs.sum(axis=1)==line[0,i,b].sum())
            cand = line[:,i,b]
            assert np.all(cand[:,0]==cand[0,0]) and np.all(cand.sum(axis=1)==cand[0].sum())
            def encode(a):
                assert np.max(abs(a))<=32
                return a[:,1:4]@np.array([1,65,65**2])
            keep &= np.isin(encode(cand),encode(pairs))
    return pool[keep]


def all_second(spec,raw,patterns,stats):
    s,d = raw.sum(axis=2)//2,(raw[:,:,0]-raw[:,:,1])//2
    start = spec[:,8]
    pools = [np.array(list(adjacent(s,d,*spec,*start,j,863//3,8))) for j in (1,2,3)]
    stats['pool_sizes'] = list(map(len,pools))
    pools = [paired_filter(patterns,start,r,j) for j,r in enumerate(pools,1)]
    stats['paired'] = list(map(len,pools))
    keys = [key8(r,spec[:,i]+start-spec[:,0]) for i,r in enumerate(pools,1)]
    stats['joined'] = 0
    lookup = np.zeros((4,4,2,17**3),dtype=np.int64)
    for index,options in patterns.items():
        lookup[index][packed(np.array(list(options)))] = list(map(len,options.values()))
    ii,jj,bb = np.indices((4,4,2))
    for p,q,r in triple_match(*keys):
        stats['joined'] += len(p)
        extra = np.stack((np.broadcast_to(start,pools[0][p].shape),pools[0][p],pools[1][q],
                          pools[2][r]),axis=1)
        target = np.einsum('ntbij,tx,ba->nixaj',extra,walsh[:4,:4],walsh[:2,:2])
        assert not np.any(target%8)
        wanted = target//8
        k = packed(wanted)
        good = (abs(wanted)<=8).all(axis=(1,2,3,4))
        k[~good] = 0
        counts = lookup[ii,jj,bb,k].prod(axis=(2,3))
        for h in np.flatnonzero((counts>0).all(axis=1)&good):
            yield wanted[h],tuple(map(int,counts[h]))


def split_choices(patterns,h,i):
    acts = []
    for j,b in product(range(4),range(2)):
        choices = patterns[i,j,b][tuple(h[i,j,b])]
        shifts = []
        for a,c in choices:
            line = (a-c).T@np.array([1,-1,1,-1])//2
            shifts.append(tuple(line[slots]))
        assert len(set(shifts))==len(shifts)
        acts.append(np.asarray(shifts,dtype=np.int64))
    return acts


def row_corr(acts):
    sizes = tuple(map(len,acts))
    idx = np.indices(sizes).reshape(8,-1)
    f = np.stack([a[v] for a,v in zip(acts,idx)],axis=1)
    assert np.all(f.sum(axis=-1)==f[0].sum(axis=-1))
    return np.stack([(f*np.roll(f[:,np.arange(8)^t],k,axis=2)).sum(axis=(1,2))
                     for t,k in product(range(8),(1,2))],axis=1)


def pairing(sizes):
    return min([list(p)+[i for i in range(4) if i not in p] for p in combinations(range(4),2)],
               key=lambda q:sum(sizes[q[j]]*sizes[q[j+1]] for j in (0,2)))


def row_residues(acts,weights):
    # Sum each pair's two ordered contributions before expanding the product.
    out = np.zeros(tuple(map(len,acts)),dtype=np.uint64)
    for i,u in enumerate(acts):
        for j in range(i,8):
            v = acts[j]
            shape = [1]*8
            shape[i],shape[j] = len(u),len(v)
            for k in (1,2):
                if i==j:
                    r = (u*np.roll(u,k,axis=1)).sum(axis=1)
                else:
                    r = u@(np.roll(v,k,axis=1)+np.roll(v,-k,axis=1)).T
                out += r.reshape(shape).astype(np.uint64)*weights[2*(i^j)+k-1]
    return out.ravel()


def sweep(spec,raw,z):
    patterns = merge_opts(choices4(raw,z))
    x = np.arange(32)
    perm = x^((x&4)<<1)
    assert np.array_equal(raw,raw[:,perm])
    assert np.array_equal(walsh[:8],walsh[:8,perm])
    assert np.array_equal(walsh[8,perm],walsh[12])
    stats = dict(fixed_walsh=list(range(9)),alternative_fixed_walsh=list(range(8))+[12],
                 fixed_8=spec[:,8].tolist(),perm=perm.tolist(),modulus=2**63)
    entries = list(all_second(spec,raw,patterns,stats))
    assert len({h.tobytes() for h,c in entries})==len(entries)
    assert stats['pool_sizes']==[8131,32143,33478]
    assert stats['paired']==[1387,11818,12096]
    assert stats['joined']==169057 and len(entries)==2246
    stats['tables'] = len(entries)
    stats['joint_candidates'] = sum(prod(c) for h,c in entries)
    stats['max_candidates'] = max(prod(c) for h,c in entries)
    target = np.array([-32]*4+[0]*12)
    # The dot product modulo 2^63 is additive. Any exact match necessarily
    # gives two equal residues with opposite tags in the sorted vector.
    weights = np.array([int(sha256(bytes([j])).hexdigest()[:16],16) for j in range(16)],
                       dtype=np.uint64)
    stats['weights'] = list(map(int,weights))
    stats['pair_sums'] = 0
    stats['collision_tables'] = []
    for index,(h,sizes) in enumerate(entries):
        order = pairing(sizes)
        acts = [split_choices(patterns,h,i) for i in order]
        rows = [row_residues(x,weights) for x in acts]
        if index<40 or index%100==0:
            for x,r in zip(acts,rows):
                assert np.array_equal(r,row_corr(x).astype(np.uint64)@weights)
        assert list(map(len,rows))==[sizes[i] for i in order]
        a,b,c,d = rows
        n = len(a)*len(b)
        tagged = np.empty(n+len(c)*len(d),dtype=np.uint64)
        left,right = tagged[:n].reshape(len(a),-1),tagged[n:].reshape(len(c),-1)
        np.add(a[:,None],b,out=left)
        np.subtract((target.astype(np.uint64)@weights)-c[:,None],d,out=right)
        tagged <<= 1
        right |= 1
        stats['pair_sums'] += len(tagged)
        tagged.sort()
        if np.any((tagged[1:]^tagged[:-1])==1):
            stats['collision_tables'].append(index)
        if index%250==0:
            print(index,stats['pair_sums'],stats['collision_tables'],flush=True)
    assert stats['joint_candidates']==1511509205789952
    assert stats['pair_sums']==3943520476
    assert not stats['collision_tables']
    return stats


def final_split(raw,w):
    opts = merge_opts(choices4(raw,w))
    p = w[:,:8]+w[:,16:24]-w[:,8:16]-w[:,24:]
    h = (p[:,:4]+p[:,4:])//2
    data = [row_corr(split_choices(opts,h,i)) for i in range(4)]
    sizes = list(map(len,data))
    order = pairing(sizes)
    a,b,c,d = (data[i] for i in order)
    # Unresolved frequencies: 12,13,14,15 in each of the two Walsh halves.
    target = np.array([-32]*4+[0]*12)
    left = (a[:,None,:]+b).reshape(-1,16)
    right = (target-c[:,None,:]-d).reshape(-1,16)
    assert not np.any((left-left[0])%4) and not np.any((right-left[0])%4)
    checks = []
    for m in (3,5,7,8,16,32):
        scale = 4 if not m%4 else 1
        radix = m//scale
        weights = radix**np.arange(16,dtype=np.int64)
        def bins(x):
            digits = ((x-left[0])//scale)%radix
            return np.unique(digits@weights,return_counts=True)
        x,n = bins(left)
        y,k = bins(right)
        common,i,j = np.intersect1d(x,y,assume_unique=True,return_indices=True)
        checks.append(dict(mod=m,left=len(x),right=len(y),shared=len(common),
                           matches=int(n[i]@k[j])))
    assert [r['matches'] for r in checks]==[5936,4,0,4822496,66,0]
    def exact(x):
        assert np.max(abs(x))<32768
        return x.astype(np.int16).view('V32').ravel()
    common = np.intersect1d(exact(left),exact(right))
    return dict(row_counts=sizes,total=prod(sizes),order=order,
                left=len(left),right=len(right),modular=checks,shared_exact=len(common))


def normalized_relations(m):
    # Normalize one nonzero entry to 1, use column signs to center the
    # others in [1,15], and recover the last entry by the norm modulo 31.
    if m==1:
        return
    if m==2:
        assert 30 not in {i*i%31 for i in range(1,16)}
        return
    root = np.zeros(31,dtype=np.int64)
    root[np.arange(1,16)**2%31] = np.arange(1,16)
    width = (m-3)//2
    for middle in range(1,16):
        a = np.array(list(combinations_with_replacement(range(1,middle+1),width)),
                     dtype=np.int64)
        b = np.array(list(combinations_with_replacement(range(middle,16),m-3-width)),
                     dtype=np.int64)
        z = -1-middle**2-(a*a).sum(axis=1)[:,None]-(b*b).sum(axis=1)
        c = root[z%31]
        i,j = np.nonzero(c>=(b[:,-1] if b.shape[1] else middle))
        if len(i):
            yield np.column_stack((np.ones(len(i),dtype=np.int64),a[i],
                                   np.full(len(i),middle),b[j],c[i,j]))


def surviving_relations(m):
    table = abs((np.arange(1,16)[:,None]*np.arange(16)+15)%31-15)
    tested = 0
    kept = []
    classes = set()
    for rows in normalized_relations(m):
        assert np.all((rows*rows).sum(axis=1)%31==0)
        tested += len(rows)
        for mult in table:
            v = mult[rows]
            n = (v*v).sum(axis=1)//31
            # Odd y has all 124 entries nonzero. Even y=2h satisfies
            # n=||h||^2 >= ||h||_1 >= 2 max |x|, and ||x||_1 >= 62.
            good = np.where(n%2,n>=31,(n>=2*v.max(axis=1))&(v.sum(axis=1)>=62))
            rows = rows[good]
            if not len(rows):
                break
        kept.extend(rows)
        for r in rows:
            classes.add(min(tuple(sorted(map(int,v))) for v in table[:,r]))
    return tested,kept,sorted(classes)


def short_options(rows,seed):
    # Additive hash collisions only enlarge the permitted set of digits.
    size = 1<<22
    codes = np.array([0]+[int(sha256(seed+bytes([j])).hexdigest()[:8],16)%size
                          for j in range(1,16)],dtype=np.uint32)
    lookup = np.zeros(size,dtype=np.uint16)
    coeff = ((np.arange(4096)[:,None]>>np.arange(12))%2).astype(np.uint32)
    for row in rows:
        v = np.array(row[1:])
        key = (coeff@codes[v])%size
        choices = np.bitwise_or.reduce(((1-coeff)<<v).astype(np.uint16),axis=1)
        np.bitwise_or.at(lookup,key,choices|1)
    return codes,lookup


@cache
def rotate_mask(a):
    out = np.zeros(65536,dtype=np.uint32)
    for j in range(1,31):
        i = abs((a*j+15)%31-15)
        out |= ((np.arange(65536,dtype=np.uint32)>>i)&1)<<j
    return out


def support14(x,allowed,seed=b'',batch=4096):
    # The 13 nonzero columns of x have distinct slopes r_i = -y_i/x_i.
    # The remaining column is (0,1). Thus each short direction has the
    # multiset {1} together with the 12 residues |x_j(r_i-r_j)| for j!=i.
    codes,lookup = short_options(allowed,seed)
    mask = len(lookup)-1
    t = np.arange(31)
    delta = t[:,None]-t
    log = Counter()
    def extend(slopes,h):
        i = slopes.shape[1]
        log[i] += len(slopes)
        if i==13:
            yield from slopes
            return
        inc = codes[abs((x[i]*delta+15)%31-15)]
        available = rotate_mask(x[i])
        for start in range(0,len(slopes),batch):
            r = slopes[start:start+batch]
            k = h[start:start+batch]
            bits = np.full(len(r),0x7fffffff,dtype=np.uint32)
            # y -> -y, followed by negating its last coordinate, preserves x.
            if i==1:
                bits &= 65535
            if x[i]==x[i-1]:
                bits &= np.uint32(0x7fffffff)<<(r[:,-1]+1)
            rows = np.arange(len(r))
            for j in range(i):
                q = r[:,j]
                digits = lookup[k[rows,q]]
                possible = available[digits]
                bits &= (possible<<q)|(possible>>(31-q))
            good = np.flatnonzero(bits)
            if not len(good):
                continue
            choices = (bits[good,None]>>t)&1
            u,v = np.nonzero(choices)
            u = good[u]
            ok = lookup[k[u,v]]!=0
            u,v = u[ok],v[ok]
            if not len(u):
                continue
            nxt = (k[u]+inc[v])&mask
            viable = (lookup[nxt]!=0).sum(axis=1)>=13
            if np.any(viable):
                child = np.column_stack((r[u[viable]],v[viable])).astype(np.uint32)
                yield from extend(child,nxt[viable])
    base = codes[abs((x[0]*t+15)%31-15)]
    result = list(extend(np.zeros((1,1),dtype=np.uint32),base[None,:]))
    return log,result


def plane14(small,classes,reverse=False):
    # Choose x of the first type occurring among the 14 weight-13 directions.
    # Its column of zeros lets us normalize the second generator y to end in 1.
    table = abs((np.arange(1,16)[:,None]*np.arange(16)+15)%31-15)
    order = sorted(classes,key=lambda x:sorted(Counter(x).values(),reverse=True),
                   reverse=not reverse)
    labels = [order.index(min(tuple(sorted(map(int,v))) for v in table[:,r])) for r in small]
    summary = []
    for i,x in enumerate(order):
        x = tuple(sorted(x,key=lambda a:(-x.count(a),a)))
        allowed = [r for r,b in zip(small,labels) if b>=i]
        nodes,left = support14(x,allowed,b'reverse' if reverse else b'')
        print('support14',i,len(allowed),max(nodes),len(left),flush=True)
        assert not left
        summary.append(dict(x=x,allowed=len(allowed),prefix_counts=[nodes[j] for j in range(1,14)]))
    return summary


def frame_frequencies():
    # Two rows on one side are 8a,8b, with a,b supported on four columns.
    # The other two rows C,F satisfy g*C+h*F == 0 (mod 8) if the opposite
    # side has a saturated row. Search a short integral relation of K.
    pairs = [(u,v) for u in range(1,16) for v in range(u,16) if (u*u+v*v+1)%31==0]
    slopes = [(1,h) for h in range(8)]+[(g,1) for g in range(0,8,2)]
    certificates = []
    for u,v in pairs:
        for g,h in slopes:
            candidates = []
            for r,s in product(range(-6,7),repeat=2):
                if (r*h-s*g)%8:
                    continue
                alpha = (u*r+v*s+15)%31-15
                beta = (v*r-u*s+15)%31-15
                norm = 4*(alpha**2+beta**2+r**2+s**2)
                assert norm%124==0
                n = norm//31
                if 2*max(abs(alpha),abs(beta))>n:
                    candidates.append((n,alpha,beta,r,s))
            n,alpha,beta,r,s = min(candidates)
            assert any((r-k*g)%8==(s-k*h)%8==0 for k in range(8))
            certificates.append(dict(pair=[u,v],direction=[g,h],r=r,s=s,
                                     alpha=alpha,beta=beta,n=n))
    assert len(certificates)==48
    # A third saturated row on the same side also gives a direction (1,0).
    # If both sides have spectra divisible by four, G=D/4 and L=E/4 have
    # row norm squared 16. Write p,q for the row counts of entries +/-2.
    cols = np.array(list(product(range(-2,3),repeat=4)))
    counts = np.array(list(product(range(5),repeat=4)))
    counts = counts[(counts==4).sum(axis=1)<=1]
    def permitted(w):
        ok = []
        for q in counts:
            # For each column c of G, |W^T c| <= ||L_i||_1/2 = 8-q_i.
            usable = cols[(abs(cols@w)<=8-q).all(axis=1)]
            forced_zero = ~(abs(usable)==2).any(axis=0)
            ok.append((counts[:,forced_zero]==0).all(axis=1))
        return np.array(ok)
    limits = []
    for a,b,c,d in ((2,3,3,3),(2,1,1,5)):
        w = np.array([[a,b,c,d],[b,-a,d,-c],[c,-d,-a,b],[d,c,-b,-a]])
        assert np.array_equal(w@w.T,31*np.eye(4,dtype=np.int64))
        x,y = np.nonzero(permitted(w)&permitted(w.T).T)
        sums = counts[x].sum(axis=1)+counts[y].sum(axis=1)
        limits.append(dict(matrix=w.tolist(),max_pure=int(sums.max()),
                           cases=int((sums==sums.max()).sum())))
    assert [z['max_pure'] for z in limits]==[16,13]
    return dict(certificates=certificates,both_sides_max_saturated_rows=2,
                divisible_four=limits)


def kernel_bound():
    # A has 124 rows and orthogonal sign columns. For a centered relation x,
    # A x = 31 y, y^2 = 4 n, n = x^2/31, and A^T y = 4 x.
    checks = []
    for m in range(1,14):
        tested,kept,classes = surviving_relations(m)
        checks.append(dict(size=m,normalized=tested,survivors=len(kept),orbits=len(classes)))
    assert all(c['survivors']==0 for c in checks[:-1])
    assert checks[-1]['survivors']==152 and checks[-1]['orbits']==17
    relation = [1,1,1,2,4,6,6,8,10,10,12,13,14]
    weights = ('01200300014213030101003500120000200004020400030010102031021001211040'
               '00003001010003010130201312010002303000022100210000111040003200002300')
    signs = 1-2*((np.arange(4096)[:,None]>>np.arange(13))%2)
    patterns = signs[signs@relation%31==0]
    witness = np.repeat(patterns,list(map(int,weights)),axis=0)
    assert witness.shape==(124,13) and not np.any(witness@relation%31)
    assert np.array_equal(witness.T@witness,124*np.eye(13,dtype=np.int64))
    return dict(checks=checks,classes=classes,plane14=plane14(kept,classes),relation=relation,
                frequencies=frame_frequencies(),
                signs=[''.join('+' if x>0 else '-' for x in r) for r in witness])


def solve():
    for s,d in find():
        found = lift(s,d)
        if found is not None:
            x,y,sgn = found
            mid = refine4(s,d,x,y)
            if mid is None:
                continue
            result = refine8(s,d,*mid[:2])
            if result is not None:
                return s,d,*result
    raise ValueError('no witness')


def error(f):
    m = f.shape[1]
    n = f.shape[3]
    out = np.empty((m,2,n),dtype=np.int64)
    for t,b,z in product(range(m),range(2),range(n)):
        shifted = f[:,np.arange(m)^t][:,:,np.arange(2)^b][:,:,:, (np.arange(n)+z)%n]
        goal = 3452*(t==b==z==0)+(13//n)*(128//m-128*(t==0))
        out[t,b,z] = (f*shifted).sum()-goal
    return out


def recheck(words):
    assert len(words)==4 and all(len(w)==832 and set(w)=={'+','-'} for w in words)
    f = np.array([[1 if c=='+' else -1 for c in w] for w in words]).reshape(4,32,2,13)
    assert np.array_equal(f,f[:,:,:,np.arange(13)*3%13])
    raw = f.sum(axis=3)
    s = raw.sum(axis=2)//2
    d = (raw[:,:,0]-raw[:,:,1])//2
    assert np.array_equal(verify(s,d),raw)
    assert not np.any(error(raw[:,:,:,None]))
    half = np.stack((f.sum(axis=2)//2,(f[:,:,0]-f[:,:,1])//2))
    spec = np.einsum('cx,ijxz->icjz',walsh,half)
    blocks = []
    for i,t in product(range(2),range(32)):
        line = spec[i,t]
        corr = np.array([(line*np.roll(line,k,axis=1)).sum() for k in range(13)])
        target = 863*(np.arange(13)==0)-64*(i==0 and t!=0)
        assert corr.sum()==target.sum()
        if np.array_equal(corr,target):
            blocks.append((i,t))
    compressed = f.reshape(4,4,8,2,13).sum(axis=1)
    assert not np.any(error(compressed))
    second = f.reshape(4,2,2,2,4,2,13).sum(axis=(1,3)).reshape(4,8,2,13)
    assert not np.any(error(second))
    assert all((i,t) in blocks for i in range(2) for t in range(12))
    for m in (1,2,4):
        assert not np.any(error(f.reshape(4,32//m,m,2,13).sum(axis=1)))
    e = error(f)
    assert not np.any(e.sum(axis=2)) and not np.any(e.reshape(4,8,2,13).sum(axis=0))
    count = []
    for i,j,b in product(range(4),range(8),range(2)):
        choices = [v for v in product(*(fiber[k] for k in raw[i,j::8,b]))
                   if np.array_equal(np.sum(v,axis=0),compressed[i,j,b])]
        pairs = {tuple(np.array(a)+np.array(c)) for a,b,c,d in choices}
        count.append((len(choices),len(pairs)))
    split = final_split(raw,f[:,:,:,[0,1,2,4,7]])
    assert split['shared_exact']==0
    extension = sweep(spec[:,:9,:,:][:,:,:,[0,1,2,4,7]],raw,f[:,:,:,[0,1,2,4,7]])
    return dict(s=s.tolist(),d=d.tolist(),sums=[r.sum(axis=1).tolist() for r in (s,d)],
                energies=[int((r*r).sum()) for r in (s,d)],exact_projections=[64,26,52,104,208,208],
                projections_208_bits=[[1,2,4],[1,2,8]],joint_416=split,sweep_416=extension,
                exact_walsh=blocks,zero_error=int((e==0).sum()),
                histogram=sorted(Counter(map(int,e.ravel())).items()),
                compatible_signs=prod(x for x,y in count),splits=prod(y for x,y in count),
                cell_counts=sorted(Counter(count).items()),signs=words)


if __name__=='__main__':
    assert __debug__
    s,d,u,v,sign = solve()
    sign = merge_second(s,d,u,v,sign,limit=1)
    words = [''.join('+' if t==1 else '-' for t in a.ravel()) for a in sign[:,:,:,slots]]
    result = recheck(words)
    assert result['s']==s.tolist() and result['d']==d.tolist()
    print(result['exact_projections'],result['zero_error'],len(result['exact_walsh']))
    print(result['compatible_signs'],result['splits'])
    data = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
                dependency=sha256(Path(__file__).with_name('walsh32.py').read_bytes()).hexdigest(),
                slots=slots,result=result,frame124=kernel_bound())
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
