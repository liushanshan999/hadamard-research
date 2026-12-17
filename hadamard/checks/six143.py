"""Index-six cores invariant under the C6 reflection and odd-order multipliers."""
import json
from pathlib import Path
import subprocess
import sys
from hashlib import sha256
from coupled143 import costs,patterns


def main(executable,slack=69,lift=False):
    p=list(patterns(pure=True))
    assert len(p)==60
    minimum={r:min(costs(r,True))for w in p for r in w}
    assert len(minimum)==52
    spare=[73-sum(minimum[r]for r in w)for w in p]
    indices=sorted((i for i,k in enumerate(spare)if k<=slack and (not lift or k>=51)),key=lambda i:spare[i])
    rows=sorted({r for i in indices for r in p[i]})
    budget={r:minimum[r]+max(spare[i]for i in indices if r in p[i])for r in rows}
    cmds=[r[:4]+(budget[r],)for r in rows]
    cmds.extend(tuple(rows.index(r)for r in p[i])+(-1,) for i in indices)
    pack='\n'.join(' '.join(map(str,v))for v in cmds)+'\n'
    cases=[]
    words=kept=signatures=0
    with subprocess.Popen([executable],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                          encoding='utf8')as proc:
        proc.stdin.write(pack)
        proc.stdin.close()
        for row in rows:
            n,m,*t=map(int,proc.stdout.readline().split())
            assert n==sum(v for k,v in costs(row,True).items()if k<=budget[row])
            words+=n
            kept+=m
            signatures+=sum(t[1::2])
        for i in indices:
            tag,*rest=proc.stdout.readline().split()
            if lift:
                assert tag=='L'
                n,joint,q,r,h=map(int,rest)
                cases.append(dict(index=i,order=p[i],spare=spare[i],matches=n,compatible=joint,
                                  phase_choices=q,energy_filtered=r,full=h))
                print(i,n,joint,q,r,h,flush=True)
                continue
            assert tag=='M'
            a,b,n,joint,*w=map(int,rest)
            witness=[w[k:k+8]for k in range(0,len(w),8)]
            if n:
                assert len(witness)==4
                assert list(map(sum,zip(*witness)))==[863,0]+[797,0]*3
            cases.append(dict(index=i,order=p[i],spare=spare[i],links=a,probes=b,
                              matches=n,compatible=joint,one_signature_tuple=witness))
            print(i,a,b,n,joint,flush=True)
        assert proc.wait()==0
    source=Path(__file__)
    data=dict(all_profiles=len(p),tested=len(indices),max_spare=slack,rows=len(rows),
              words=words,kept=kept,signatures=signatures,cases=cases,
              cpp_sha256=sha256(source.with_suffix('.cpp').read_bytes()).hexdigest())
    print('profiles, signatures, matches',len(indices),signatures,sum(t['matches']for t in cases))
    if lift:
        source=source.with_name('lift143.cpp')
        data['lift_sha256']=sha256(source.read_bytes()).hexdigest()
    source.with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')


if __name__=='__main__':
    main(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 69,'lift' in sys.argv[3:])
