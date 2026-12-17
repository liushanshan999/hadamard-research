"""Exact checks on one alternative residual and on all diagonal sign masks."""
from pathlib import Path
from itertools import product
import json
import numpy as np

records=[]
for p in (5,13,17,29,37):
    I=np.eye(p,dtype=np.int64)
    J=np.ones_like(I)
    residues={a*a%p for a in range(1,p)}
    U=np.array([[0 if a==b else 1 if (a-b)%p in residues else -1
                 for b in range(p)] for a in range(p)],dtype=np.int64)
    assert np.array_equal(U@U,p*I-J)
    W=np.array([[(-1)**((a&b).bit_count()) for b in range(4)] for a in range(4)])
    F=[np.outer(v,v) for v in W]
    D=np.ones((4,4),dtype=np.int64)-2*np.eye(4,dtype=np.int64)
    R=np.kron(F[0],U)+np.kron(D,I)
    assert (abs(R)==1).all() and (R==R.T).all()
    v=np.ones(4*p,dtype=np.int64)
    assert (R@v==2*v).all()
    assert np.array_equal(R@R,4*np.eye(4*p,dtype=np.int64)+
        4*np.kron(F[0],p*I-J+U))
    # Enumerate B = A tensor U + D' tensor I. For the row sums to be
    # 2 modulo 4, the Walsh coefficients of D' are all +/-2.
    masks=[sum(c[j]*F[j] for j in range(4))//4 for c in product((-2,2),repeat=4)]
    masks=[a for a in masks if (abs(a)==1).all()]
    assert len(masks)==8
    # Include both flat Walsh spectra and rank-one +/-F_j for A.
    As=masks+[sgn*f for f in F for sgn in (-1,1)]
    count=0
    for A in As:
        for B in masks:
            # On contrasts the two U eigenvalues are +/-sqrt(p).
            # A scalar Gram requires the coefficient of U to vanish.
            lam=[int((W[:,i]@(A@W[:,i]))//4) for i in range(4)]
            mu=[int((W[:,i]@(B@W[:,i]))//4) for i in range(4)]
            if all(2*x*y % 32 == 0 for x,y in zip(lam,mu)):
                count+=1
    assert not count
    records.append(dict(P=p,order=4*p,oldSpecialSquare=(4*p-2)**2,
                        newSpecialSquare=4,offDiagonalMasks=len(As),diagonalMasks=len(masks),
                        compatibleModulo32=count))
Path(__file__).with_name('blocks.json').write_text(json.dumps(records,indent=2)+'\n')
print(records)
