"""Independent enumerative check of the common multiplier group restriction."""
from collections import Counter
from itertools import product


def mul(A, B):
    a,b,c,d=A
    e,f,g,h=B
    return ((a*e+b*g)%5,(a*f+b*h)%5,(c*e+d*g)%5,(c*f+d*h)%5)


I=(1,0,0,1)
MINUS=(4,0,0,4)
GL={A for A in product(range(5),repeat=4) if (A[0]*A[3]-A[1]*A[2])%5}


def order(A):
    B=I
    for k in range(1,481):
        B=mul(B,A)
        if B==I:
            return k
    raise AssertionError(A)


def eigen(A,t):
    a,b,c,d=A
    return ((a-t)*(d-t)-b*c)%5==0


def closure(H, A, allowed):
    K=set(H)
    todo=[A]
    while todo:
        B=todo.pop()
        if B in K:
            continue
        if B not in allowed:
            return
        K.add(B)
        todo.extend(mul(B,X) for X in K)
        todo.extend(mul(X,B) for X in K)
    return frozenset(K)


def run():
    assert len(GL)==480
    orders={A:order(A) for A in GL}
    print('orders',sorted(Counter(orders.values()).items()))
    assert all(eigen(A,2) or eigen(A,3) for A in GL if orders[A]==4)
    involutions={A for A in GL if orders[A]==2 and A!=MINUS}
    triples={A for A in GL if orders[A]==3}
    assert all(eigen(A,1) and eigen(A,4) for A in involutions)
    assert all(not any(eigen(A,t) for t in range(5)) for A in triples)
    allowed={I}|involutions|triples
    groups={frozenset({I})}
    todo=list(groups)
    while todo:
        H=todo.pop()
        for A in allowed-H:
            K=closure(H,A,allowed)
            if K and K not in groups:
                groups.add(K)
                todo.append(K)
    counts=Counter(tuple(sorted(orders[A] for A in H)) for H in groups)
    print('allowed subgroups',counts)
    assert counts == {(1,): 1, (1,2): 30, (1,3,3): 10, (1,2,2,2,3,3): 20}
    rot=(0,1,4,4)
    swap=(0,1,1,0)
    S3=closure(closure({I},rot,allowed),swap,allowed)
    assert len(S3)==6
    assert all(any(all(mul(m,A) in {mul(B,m) for B in H} for A in S3)
                   for m in GL) for H in groups if len(H)==6)


if __name__=='__main__':
    run()
