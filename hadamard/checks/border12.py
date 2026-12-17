"""Complete a sign core from its row Gram alone. No column data or group required."""
from hashlib import sha256
from itertools import permutations, product
from pathlib import Path
import json
import numpy as np


H = np.array([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]],dtype=np.int64)
Q = np.array([[0,1,1,1],[-1,0,1,-1],[-1,-1,0,1],[-1,1,-1,0]],dtype=np.int64)


def eye(n):
    return np.eye(n,dtype=np.int64)


def equal(a,b):
    if not np.array_equal(a,b):
        raise ArithmeticError("Failed integer matrix identity")


def fixed_frame():
    c = np.zeros((12,12),dtype=np.int64)
    for i,h,t,j in product(range(4),range(3),range(3),range(4)):
        if h == (t+i//2)%3:
            c[3*i+h,4*t+j] = H[i,j]
    d = c.copy()
    d[:3] *= -1
    w = np.kron(Q,eye(3))
    k2 = -c.T@w.T@d
    equal(abs(k2),np.full((12,12),2))
    k = k2//2
    for a,n in ((c,4),(d,4),(w,3),(k,12)):
        equal(a.T@a,n*eye(12))
    equal(c@k,-2*w.T@d)
    return c,d,w,k


def row_frame(m):
    return np.kron(eye(4),np.repeat(H[:,1:],m,axis=0))


def align(x):
    """Match each triple to triple zero using a common nonzero block."""
    n = len(x)
    xx = x.reshape(n,4,3)
    mask = (xx==0).all(axis=2)
    equal(mask.sum(axis=1),np.ones(n,dtype=np.int64))
    equal(mask.sum(axis=0),np.full(4,n//4))
    group = np.argmax(mask,axis=1)
    p = eye(12)
    for i in range(1,4):
        a = next(j for j in range(1,4) if j!=i)
        rows = xx[group==a]
        pairing = rows[:,i,:].T@rows[:,0,:]*Q[i,a]*Q[0,a]
        z = np.sign(pairing)
        equal(pairing,len(rows)*z)
        equal(z.T@z,eye(3))
        p[3*i:3*i+3,3*i:3*i+3] = z
    y = (x@p).reshape(n,4,3)
    r = np.zeros_like(x)
    for a in range(4):
        i = (a+1)%4
        r[group==a,3*a:3*a+3] = y[group==a,i,:]*Q[i,a]
    equal(x@p,r@np.kron(Q.T,eye(3)))
    equal(r.T@r,(n//4)*eye(12))
    return p,r


def complete(core):
    """Rows are four groups of four consecutive cells, each of size m."""
    a = np.asarray(core)
    n = len(a)
    if not n or n%16 or a.shape!=(n,n) or not ((a==1)|(a==-1)).all():
        raise ValueError("Expected a square sign core of order 16m")
    t = a.astype(np.int64)
    l = row_frame(n//16)
    if not np.array_equal(t@t.T,(n+12)*eye(n)-4*l@l.T):
        raise ValueError("Row Gram does not match the four prescribed groups")
    x2 = t.T@l
    equal(x2%2,np.zeros_like(x2))
    p,r = align(x2//2)
    c,d,w,k = fixed_frame()
    equal(t.T@l@p,2*r@w.T)
    result = np.block([[t,l@p@d],[c.T@r.T,k]])
    equal(abs(result),np.ones_like(result))
    return result


def gs(words):
    """Small test inputs only. Arrange each coset of 4Z first."""
    a,b,c,d = (np.array([1 if ch=='+' else -1 for ch in w],dtype=np.int64)
               for w in words)
    order = len(a)
    v = np.arange(order).reshape(-1,4).T.ravel()
    x,y = v[:,None],v[None,:]
    t = lambda f: f[(y-x)%order]
    u = lambda f: f[(-x-y)%order]
    z = lambda f: f[(x+y)%order]
    return np.block([[-t(a),u(b),u(c),u(d)], [u(b),t(a),-z(d),z(c)],
                     [u(c),z(d),t(a),-z(b)], [u(d),-z(c),z(b),t(a)]])


def record(core):
    h = complete(core)
    n = len(h)
    equal(h[:n-12,:n-12],core)
    equal(h.T@h,n*eye(n))
    equal(h@h.T,n*eye(n))
    return dict(order=n,core_preserved=True,both_grams=True,
                sha256_signed_bytes=sha256(h.astype('i1').tobytes()).hexdigest())


def orbit_test():
    # Four rays, independent orientations, arbitrary signed coordinate permutations.
    rng = np.random.default_rng(863)
    count = 0
    for perm in permutations(range(3)):
        for sign in product([-1,1],repeat=3):
            tr = eye(12)
            tr[:3,:3] = eye(3)[list(perm)]*np.array(sign)
            for i in range(1,4):
                tr[3*i:3*i+3,3*i:3*i+3] = eye(3)[rng.permutation(3)]*rng.choice([-1,1],3)
            m = 1+count%5
            rr = row_frame(m)[rng.permutation(16*m)]*rng.choice([-1,1],(16*m,1))
            align(rr@np.kron(Q.T,eye(3))@tr)
            count += 1
    return count


if __name__=='__main__':
    cases = [
        ('-+++','+-++','++-+','++++'),
        ('++-+--+-','+++++++-','+++++---','++++-+--'),
        ('++-+-++-+-+-','+++++-++-++-','+++++++-----','++++--++++--'),
        ('++-+-+--+-++--+-','+++++-++-+++-+--','+++++-++++------','++++-++++-+++---'),
        ('+++-+-++--++-+--','+++++-++++-+-++-','+++++-++++------','+++++-+--+-++---'),
    ]
    rng = np.random.default_rng(3452)
    tests = []
    for words in cases:
        t = gs(words)
        shuffled = t[:,rng.permutation(len(t))]*rng.choice([-1,1],len(t))
        tests.append(dict(words=words,raw=record(t),signed_column_permutation=record(shuffled)))
    bad = t.copy()
    bad[0,0] *= -1
    try:
        complete(bad)
    except ValueError:
        pass
    else:
        raise ArithmeticError("Invalid Gram was accepted")
    data = dict(source=sha256(Path(__file__).read_bytes()).hexdigest(),
                alignment_trials=orbit_test(),reject_bad_gram=True,examples=tests,
                corner=fixed_frame()[3].tolist())
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
    print([(t['raw']['order'],t['signed_column_permutation']['both_grams']) for t in tests])
