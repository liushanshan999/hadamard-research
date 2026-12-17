"""Construct and check a 432-point supplementary four-set with PAF +4."""
from collections import Counter
from hashlib import sha256
from pathlib import Path


W = (
    (76595293, 122042833, 73387885, 95005694),
    (379235, 133838492, 73969308, 2486947),
    (133838492, 379235, 60248418, 131206228),
    (57622434, 12174894, 60829843, 39736585),
)
ORBITS = ((1, 2, 4, 8, 15), (3, 6, 12, 7, 14), (5, 10, 11, 9, 13))


def signs(mask):
    return [1 if mask & (1 << i) else -1 for i in range(27)]


def lift():
    rows=[]
    for j, quad in enumerate(W):
        a=list(map(signs,quad))
        assert all(sum(f[h]+f[-h] for f in a[:3])==0 for h in range(1,27))
        for h in range(27):
            assert sum(f[x]*f[(x+h)%27] for f in a for x in range(27)) == (
                108 if h==0 else 4 if j==0 else 0)
        rows.append(a)
    out=[]
    for i in range(4):
        f=[]
        for y in range(27):
            val=[a[i][y] for a in rows]
            assert sum(val)==0
            u=val[0]
            k=val[1:].index(u)
            exc=(i<3 and y==0)
            assert not exc or u==1
            f.append(u if exc else -u)
            f.extend(-u if x in ORBITS[k] else u for x in range(1,16))
        out.append(f)
    return out


def verify(out):
    assert len(out)==4 and all(len(f)==432 and set(f)=={-1,1} for f in out)
    def step(x):
        return 2*x ^ (31 if x>=8 else 0)
    for f in out:
        assert all(f[16*y+x]==f[16*y+step(x)] for y in range(27) for x in range(16))
    paf = [sum(f[16*y+x]*f[16*((y+h)%27)+(x^v)] for f in out
               for x in range(16) for y in range(27)) for h in range(27) for v in range(16)]
    print("sums",list(map(sum,out)),"PAF",Counter(paf))
    assert paf==[1728]+[4]*431
    return out


def from_text(path):
    raw=path.read_bytes()
    lines=raw.decode("ascii").splitlines()
    assert len(lines)==4 and all(len(r)==432 and set(r)=={"+","-"} for r in lines)
    blocks=[[i for i,c in enumerate(row) if c=="-"] for row in lines]
    assert list(map(len,blocks))==[229,213,197,198]
    tally=Counter(16*((a//16-b//16)%27)+((a^b)&15)
                  for block in blocks for a in block for b in block)
    assert [tally[i] for i in range(432)]==[837]+[406]*431
    canonical=("\n".join(lines)+"\n").encode("ascii")
    assert sha256(canonical).hexdigest()=="b268684049d3eb25dd62abaf851deb543610fb422da6718c5b6cc156243d7e9c"
    print("differences",Counter(tally.values()),"SHA256 (LF)",sha256(canonical).hexdigest())
    return [[1 if c=="+" else -1 for c in r] for r in lines]


def frame_frequencies(cert):
    squares=[]
    for t,expected in [(7,(-13,15,-1,-6)),(2,(15,-13,-1,-6))]:
        values=tuple(sum(v*(-1)**((t&i).bit_count()) for i,v in enumerate(row))
                     for row in cert)
        assert values==tuple(2*u for u in expected)
        a,b,c,d=expected
        assert a*a+b*b+c*c+d*d==431
        first=(-a,b,c,d)
        second=(b,a,d,-c)
        inv=pow(a*a+b*b,-1,431)
        x,y,z,w=[(-a*r+b*s)*inv%431 for r,s in zip(first,second)]
        assert (x,y)==(1,0)
        squares.append(z*z%431)
        print("frequency",t,"projection",(x,y,z,w),"third square",squares[-1])
    assert squares==[236,369]


if __name__=="__main__":
    assert __debug__
    cert=from_text(Path(__file__).with_suffix(".txt"))
    assert cert==verify(lift())
    frame_frequencies(cert)
