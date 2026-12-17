"""Exhaust the two free odd coefficients in Young's binary mask construction.

Each residual is A*E+ + B*E- + C*I in the Walsh algebra. Only necessary
congruences are tested. Anticommuting masks and widths are not synthesized.
"""
from itertools import product
import json
from pathlib import Path


W = [[(-1)**((i & j).bit_count()) for i in range(4)] for j in range(4)]
spectra = [tuple(sum(a*b for a,b in zip(row,f)) for row in W)
           for f in product((-1,1),repeat=4)]
assert len(set(spectra)) == 16


def data(a,b,c):
    # Divide the scalar square by 4, and the U coefficient by 8.
    m = [(x+y)//2 for x,y in zip(a,b)]
    e = [(x-y)//2 for x,y in zip(a,b)]
    l = [x-y for x,y in zip(c,m)]
    assert all(x%2==0 for x in l+e+m)
    return (tuple((x//2)**2 for x in l),tuple((x//2)**2 for x in e),
            tuple((x*y//4) for x,y in zip(l,e)),tuple(x//2 for x in m),
            tuple(x*y//4 for x,y in zip(l,m)))


small = [data(a,b,c) for a,b,c in product(spectra,repeat=3)
         if all(a[i]+b[i]==0 for i in (0,1))]
flat = [u for u in small if u[0][0]==1]
spike = [u for u in small if u[0][0]!=1]
assert all(u[0][1]==1 for u in flat)
assert all(u[0][1]!=1 for u in spike)


def study(mod):
    # Normalise by the odd multiplicity of the flat diagonal block.
    # The other coefficient is now any odd residue modulo mod/4.
    m = mod//4
    count = {}
    for p in range(1,m,4):
        special = all_contrasts = all_directions = 0
        witness = None
        for X,Y in product(flat,spike):
            if Y[0][0]==Y[0][1]:
                continue
            for b in range(1,m,2):
                def consistent(j):
                    return (X[2][j]+b*Y[2][j])%(m//2)==0
                def contrast(j):
                    return (X[0][j]+p*X[1][j]+b*(Y[0][j]+p*Y[1][j]))%m
                goal=contrast(0)
                if not consistent(0) or not consistent(1) or contrast(1)!=goal:
                    continue
                if any((goal-X[0][j]-b*Y[0][j])%4 for j in (0,1)):
                    continue
                special+=1
                if any(not consistent(j) or contrast(j)!=goal for j in (2,3)):
                    continue
                all_contrasts+=1
                # (l + p*m)^2, using lm recovered directly from l^2 and m^2
                # is ambiguous. Reconstruct lm using the coefficient data below.
                if any((X[0][j]+p*p*X[3][j]**2+2*p*X[4][j]+
                        b*(Y[0][j]+p*p*Y[3][j]**2+2*p*Y[4][j])-goal)%m
                       for j in (2,3)):
                    continue
                all_directions+=1
                if not witness:
                    witness={'P':p,'b':b,'X':X,'Y':Y,'nOver4':goal}
        count[p]=dict(special=special,contrasts=all_contrasts,
                      allDirections=all_directions,example=witness)
    return count


if __name__=='__main__':
    report=dict(allMasks=16**3,small=len(small),flatDiagonal=len(flat),
                spikeDiagonal=len(spike),moduli={})
    for mod in (32,64,128):
        report['moduli'][mod]=study(mod)
        print(mod,[(p,x['special'],x['contrasts'],x['allDirections'])
                   for p,x in report['moduli'][mod].items()],flush=True)
    Path(__file__).with_suffix('.json').write_text(
        json.dumps(report,indent=2)+'\n',encoding='utf8')
