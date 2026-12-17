"""Check the half projection against the uncompressed core in physical coordinates."""
import json
from pathlib import Path
import numpy as np
import direct27half as half


def audit(core, record, rng):
    d,b,c,side,o = record["representative"]
    h = np.array([(x & half.REPS[d]).bit_count() % 2 for x in range(16)])
    halves = np.array([np.flatnonzero(h == i) for i in range(2)])
    reps = np.array([[x for x in row if x < (x ^ d)] for row in halves])
    idx = np.array([432*i + 16*((y+4+m)%27) + (x ^ r)
                    for i,(m,r) in enumerate(zip([0,19,19,0],[0,b,c,b^c^d]))
                    for y in range(27) for x in range(16)])
    a = (core if side else core.T)[np.ix_(idx,idx)].reshape(4,432,4,432)
    w = np.array([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])
    w[0] *= 1-2*o
    g = np.einsum('ixky,kj->ijxy',a,w)
    assert not (g%2).any()
    g //= 2
    assert not np.ptp(g.sum(-1),axis=-1).any()
    assert not ((g-g[:,:1])%2).any()
    f = half.compress(half.blocks(d,b,c,side),d,o,half.hyperplanes(d))
    assert half.sha256(f.tobytes()).hexdigest() == record['operatorsSHA256']
    image = half.equations(f)

    def project(v):
        return v.reshape(27,16,-1)[:,halves].sum(2).transpose(1,0,2).reshape(54,-1)

    def coords(v):
        x = (v ^ v.reshape(27,16,-1)[:,np.arange(16)^d].reshape(v.shape)) & 1
        xx = x.reshape(27,16,-1)[:,halves]
        assert not np.ptp(xx,axis=2).any()
        yy = v.reshape(27,16,-1)[:,reps].sum(2) & 1
        return [t.transpose(1,0,2).reshape(54,-1) for t in (xx[:,:,0],yy)]

    n = project(g[0,0]) & 1
    s,r = g[1:3,0]-g[0,0]
    assert not (project(s)%2).any() and not (project(r)%2).any()
    ops = [n,*coords(r),*coords(s),*((project(z)//2 ^ (o*n))&1 for z in (s,r))]
    for j in range(432):
        word = (1 << (27+j//16)) | ((1-int(h[j%16])) << (j//16))
        assert tuple(half.pack(t[:,j]) for t in ops) == image(word)
    for i in (1,2):
        for j in range(4):
            dd = g[i,j]-g[i,0]-g[0,j]+g[0,0]
            assert np.array_equal(project(dd)%4,2*((j>>(i-1))&1)*n)

    v = rng.integers(-216,217,size=(4,432,16))
    l = np.einsum('ijxy,jyk->ixk',g[:3],v)
    t = v.sum(0)&1
    assert np.array_equal(l[0]&1,(g[0,0]@t)&1)
    for i,z in enumerate((s,r),1):
        u = v[i]+v[3]
        bit = (z@t)&1
        lhs = project(l[i]//2-l[0]//2)
        rhs = (project(z)//2)@t + project(bit)//2 + project(bit*(l[0]&1)) + n@u
        assert np.array_equal(lhs%2,rhs%2)


def pair_limits():
    # At a fixed output time, varying the input time runs through all u=y+z+m.
    x,u = np.arange(16),np.arange(27)
    bits = half.BITS
    left,right = np.triu_indices(16,1)
    limits = {}
    for d in half.REPS:
        row = []
        for m in range(27):
            # Encode each full response by exact integer labels. Translating the
            # input removes the common b^c offset from both kernels.
            common = bits[3,(m-u)%27][:,x^d]^bits[3,(m+u)%27]
            labels = []
            for i in (1,2):
                base = bits[i,-u%27]^bits[i,u][:,x^d]
                z = common[:,None,:]^base[:,x[:,None]^x]
                sig = z[...,left[:,None]^x]^z[...,right[:,None]^x]
                keys = np.packbits(sig.transpose(1,2,0,3).reshape(16,120,-1),axis=2)
                labels.append(np.array([np.unique(k,axis=0,return_inverse=True)[1].ravel()
                                        for k in keys]))
            pairs = labels[0][:,None,:]*120 + labels[1][None,:,:]
            row.append(max(int(np.bincount(v).max()) for v in pairs.reshape(-1,120)))
        limits[d] = row
    return limits


def main():
    path = Path(__file__)
    src = path.with_name('direct27half.json')
    report = json.loads(src.read_text())
    for name,value in report['sources'].items():
        assert half.digest(path.with_name(name)) == value
    core = np.array([[1-2*((row>>i)&1) for i in range(1728)]
                     for row in half.matrix(half.functions())],dtype=np.int16)
    rng = np.random.default_rng(3452)
    for record in report['cases']:
        audit(core,record,rng)
    result = dict(classes=len(report['cases']), physicalColumnsPerClass=432,
                  liftsPerClass=16,seed=3452,reportSHA256=half.digest(src),
                  checkerSHA256=half.digest(path),maxPairMultiplicity=pair_limits())
    assert all(row == [2]*19+[4]+[2]*7 for row in result['maxPairMultiplicity'].values())
    print(result)
    path.with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')


if __name__ == '__main__':
    assert __debug__
    main()
