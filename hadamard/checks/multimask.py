"""Binary lifting for balanced Walsh-Paley masks. All arithmetic is integral."""
from itertools import combinations_with_replacement
from functools import lru_cache
from pairs import small


def columns(P, data):
    a,b,c,d,e=data
    return (tuple(x+P*y for x,y in zip(a,b))+
            tuple(2*x for x in c)+
            tuple(y-2*z-P*w*w for y,z,w in zip(b,e,d)))


def search(p,m,bits):
    # The last two width entries must vanish, and choose a prescribed s1.
    full=1<<bits
    atoms=sorted(set(columns(p,d) for d in small))
    assert all(sum(u[:4])-sum(u[8:])==4*p for u in atoms)
    def reduced(u):
        return tuple(x%full for x in u[:8]+u[9:])
    bank={reduced(u):u for u in atoms}
    def branch(u):
        return tuple(x%2 for x in u)
    choices={}
    for u in bank:
        choices.setdefault(branch(u),[]).append(u)
    cnt=[0]*bits
    @lru_cache(None)
    def visit(i,r):
        cnt[i]+=1
        if i==bits-1:
            group=choices.get(r)
            return (group[0],) if group else None
        mask=(1<<(bits-i-1))-1
        for u in choices.get(branch(r),()):
            z=visit(i+1,tuple(((x-y)//2)&mask for x,y in zip(r,u)))
            if z:
                return (u,)+z
        return None
    target=(m,)*4+(0,)*7
    for a in bank:
        z=visit(0,tuple((x-y)%full for x,y in zip(target,a)))
        if z:
            res=[bank[u] for u in (a,)+z]
            return cnt,res
    return cnt,None


if __name__=='__main__':
    for p in range(1,16,4):
        for m in range(1,16,2):
            cnt,res=search(p,m,4)
            print(p,m,cnt,bool(res),flush=True)
            if res and m==1:
                print(res,flush=True)
