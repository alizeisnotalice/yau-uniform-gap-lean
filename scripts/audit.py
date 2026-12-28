#!/usr/bin/env python3
"""Recheck the frozen explicit project modules and exact named standard-axiom ledger."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
V = ROOT / 'verification'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
manifest = json.loads((V / 'source-sha256.json').read_text())
expected = json.loads((V / 'named-axiom-ledger.json').read_text())

def check_source():
    for name, digest in manifest.items():
        assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, name

check_source()
modules = sorted(name for name in manifest if name.endswith('.lean'))
subprocess.run(['lake', 'build', *modules], cwd=ROOT, check=True)
with tempfile.TemporaryDirectory(prefix='yau-gap-audit-') as td:
    audit = Path(td) / 'Audit.lean'
    audit.write_text('module\nimport YauGap\nimport Solution\n')
    subprocess.run(['lake', 'env', 'lean', str(audit)], cwd=ROOT, check=True)
    paths = subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=ROOT,text=True).strip().split(os.pathsep)
    prefix = subprocess.check_output(['lake','env','lean','--print-prefix'],cwd=ROOT,text=True).strip()
    paths.append(str(Path(prefix) / 'lib/lean'))
    names = sorted(expected)
    req = {'imports':[{'module':m,'importAll':False,'isExported':True,'isMeta':False} for m in ('YauGap','Solution')], 'searchPath':list(dict.fromkeys(paths)), 'consts':names}
    proc = subprocess.run(['lake','collect-axioms',str(audit),'--no-build','--no-cache'],input=json.dumps(req)+'\n',cwd=ROOT,check=True,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    rows = json.loads([line for line in proc.stdout.splitlines() if line.strip()][-1])
    assert isinstance(rows,list) and len(rows)==len(names)
    for name,row in zip(names,rows):
        assert isinstance(row,list) and set(row)<=allowed, (name,row)
        assert set(row)==set(expected[name]), (name,row,expected[name])
check_source()
print(f'{len(modules)} explicit Lean modules; {len(expected)} named declarations; all exact standard-axiom sets match.')
