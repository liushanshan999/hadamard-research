"""Rebuild standalone proofs; --extend reuses hash-checked records of earlier builds."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
options = argparse.ArgumentParser(description=__doc__)
options.add_argument('--extend', action='store_true')
args = options.parse_args()
project = Path(__file__).resolve().parents[1]
root = project.parent
math = root / '.tooling/as-formal/mathlib'
lean = root / '.tooling/lean-4.22.0-windows/bin/lean.exe'
revision = subprocess.check_output(['git','rev-parse','HEAD'],cwd=math,text=True).strip()
version = subprocess.check_output([lean,'--version'],text=True).strip()
assert revision == '79e94a093aff4a60fb1b1f92d9681e407124c2ca' and 'version 4.22.0,' in version
build = Path(tempfile.mkdtemp(prefix='hadamard-',dir=root/'tmp'))
libs = [math, *sorted(d for d in (math/'.lake/packages').iterdir() if d.is_dir())]
env = os.environ.copy()
env.pop('LEAN_SRC_PATH',None)
env['LEAN_PATH'] = os.pathsep.join(str(d/'.lake/build/lib/lean') for d in libs)
record = project/'checks/lean.json'
audit = dict(version=version, mathlib=revision, freshBuild=not args.extend, files={})
old = {}
if args.extend and record.is_file():
    previous = json.loads(record.read_bytes())
    if previous['version']==version and previous['mathlib']==revision and previous['exitCode']==0:
        old = previous['files']
    audit['reused'] = []
for src in sorted((project/'lean').glob('*.lean')):
    data = src.read_bytes()
    text = data.decode('utf-8')
    assert not re.search(r'\b(?:axiom|sorry|admit|sorryAx|unsafe|opaque|native_decide|run_tac|run_cmd|postulate|implemented_by|extern|elab|macro|constant)\b',text)
    names = re.findall(r'^theorem (\w+)',text,re.M)
    assert names and names == re.findall(r'^#print axioms (\w+)',text,re.M)
    obj = build/src.with_suffix('.olean').name
    cmd = [str(lean),'-DwarningAsError=true','--root='+str(src.parent),'-o',str(obj),str(src)]
    cached = old.get(src.name)
    if (cached and cached['exitCode']==0 and not cached['stderr']
            and cached['sourceSHA256']==hashlib.sha256(data).hexdigest()
            and cached['command'][:4]==cmd[:4] and cached['command'][5:]==cmd[5:]
            and (prior:=Path(cached['command'][4])).is_file()
            and prior.name==obj.name and prior.resolve().is_relative_to((root/'tmp').resolve())
            and cached['objectSHA256']==hashlib.sha256(prior.read_bytes()).hexdigest()):
        audit['reused'].append(src.name)
        entry = cached
    else:
        run = subprocess.run(cmd,env=env,cwd=math,encoding='utf8',capture_output=True)
        print(run.stdout,run.stderr,flush=True)
        if run.returncode:
            sys.exit(run.returncode)
        entry = dict(command=cmd,exitCode=run.returncode,stdout=run.stdout,
            stderr=run.stderr,sourceSHA256=hashlib.sha256(data).hexdigest(),objectSHA256=hashlib.sha256(obj.read_bytes()).hexdigest())
    deps = re.findall(r"^'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$",entry['stdout'],re.M)
    assert names == [n.split('.')[-1] for n,_ in deps]
    assert all({x.strip() for x in raw.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'} for _,raw in deps)
    assert src.read_bytes()==data
    audit['files'][src.name] = entry
assert audit['files']
audit['exitCode']=0
record.write_text(json.dumps(audit,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
