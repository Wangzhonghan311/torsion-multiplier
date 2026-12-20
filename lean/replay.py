#!/usr/bin/env python3
"""Recheck the exported theorems from an empty Lean kernel, or rebuild the sources.
    python3 -I -S replay.py
    python3 -I -S replay.py --source [--packages /path/to/.lake/packages]
Lean 4.37.0-rc2 is required. The first command does not need Mathlib.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import gzip
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
EXPORT = HERE.parent / 'data' / 'theorems.jsonl.gz'
MODULES = """Histogram Pack PackAgg Gaps Stripe Input RelativeProduct ExampleData Embed Expansion Relative BasicTables Line LineTests Inversion BaseChecks Lift PhaseData Phase Recurrence SmallTables Obstruction Counterexample Audit""".split()
TARGETS = {'TMC.counterexample', 'TMC.refutation'}
AXIOMS = {'Classical.choice', 'Quot.sound', 'propext'}
VERSION = '4.37.0-rc2'
COMMIT = '97c12b4b3a30da846df0acb6ea9bedffa21428ea'

def require(ok, why):
    if not ok:
        raise ValueError(why)

def run(cmd, root, label, env, output=None, limit=840):
    print('Checking', label, flush=True)
    start = time.monotonic()
    with subprocess.Popen(cmd, cwd=root, env=env, stdout=output) as proc:
        try:
            while proc.poll() is None:
                left = limit - (time.monotonic() - start)
                if left <= 0:
                    raise TimeoutError(label)
                try:
                    proc.wait(timeout=min(20, left))
                except subprocess.TimeoutExpired:
                    print(label, int(time.monotonic()-start), 'seconds', flush=True)
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()
        if proc.returncode:
            raise subprocess.CalledProcessError(proc.returncode, cmd)

def output_of(cmd, here):
    return subprocess.check_output(cmd, cwd=here, text=True, timeout=30).strip()

def inspect_dump(path):
    # Read name declarations and the theorem/axiom inventory. The kernel,
    # invoked separately, checks the actual mathematical dependencies.
    names = {0:''}
    targets = set()
    axioms = []
    with path.open('rb') as file:
        meta = json.loads(next(file))['meta']['lean']
        require(meta['version']==VERSION and meta['githash']==COMMIT, 'export toolchain')
        for line in file:
            if not any(token in line for token in (b'"in":',b'"axiom":',b'"thm":')):
                continue
            obj = json.loads(line)
            if 'in' in obj:
                d = obj.get('str',obj.get('num'))
                parent = names[d['pre']]
                names[obj['in']] = (parent+'.' if parent else '') + str(d.get('str',d.get('i')))
            if 'axiom' in obj:
                axioms.append(names[obj['axiom']['name']])
            if 'thm' in obj:
                name = names[obj['thm']['name']]
                if name in TARGETS:
                    targets.add(name)
    require(targets==TARGETS and set(axioms)==AXIOMS and len(axioms)==3,'export inventory')
    print('Theorems', sorted(targets), '\nAxioms', sorted(axioms), flush=True)

def check_rows(path):
    rel = []
    blocks = [[0]*40 for _ in range(3)]
    for line in path.read_text(encoding='ascii').splitlines():
        tag,*vals = line.split()
        if tag=='R':
            s,c = map(int,vals)
            rel.append((s,c))
        else:
            require(tag=='B','unknown output from Lean')
            s,t,a,b,c,d = map(int,vals)
            require(0<=s<3 and 0<=t<40 and all(0<=x<3 for x in (a,b,c,d)),'block domain')
            bit = 1 << (27*a+9*b+3*c+d)
            require(not (blocks[s][t] & bit),'repeated point')
            blocks[s][t] |= bit
    raw = (HERE/'R.txt').read_text(encoding='ascii')
    require(rel==[(x%3,x%249680) for x in map(int,raw.split())] and len(rel)==6241,
            'the formal relative set differs from R.txt')
    rows = [0]*249680
    for s,c in rel:
        for t,mask in enumerate(blocks[s]):
            j=(c+6242*t)%249680
            require(mask and rows[j]==0,'empty or overlapping row')
            rows[j] = mask
    data = b''.join(u.to_bytes(11,'little') for u in rows)
    require(data==(HERE.parent/'data/D.bin').read_bytes(),'the formal rows differ from D.bin')
    print('Lean relative points and 120 translated blocks reproduce D.bin byte for byte.',flush=True)

def compile_sources(root, packages, tools, env):
    lock = json.loads((HERE/'lake-manifest.json').read_text())
    deps = []
    for pkg in lock['packages']:
        repo = packages / pkg['name']
        lib = repo / '.lake' / 'build' / 'lib' / 'lean'
        if (repo/'.git').exists():
            rev = output_of(['git','rev-parse','HEAD'],repo)
            require(rev == pkg['rev'], 'wrong revision for '+pkg['name'])
        if lib.is_dir():
            deps.append(str(lib))
    require((packages/'mathlib/.lake/build/lib/lean/Mathlib').is_dir(),
            'pass --packages pointing at built dependencies for the pinned Mathlib')
    env['LEAN_PATH'] = os.pathsep.join([str(root)]+deps)
    expected = subprocess.check_output([sys.executable,'-I','-S',str(HERE/'gaps.py')],timeout=20)
    require(expected==(HERE/'Input.lean').read_bytes(), 'R.txt and Input.lean differ')
    for name in MODULES:
        source = HERE/(name+'.lean')
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',
                              source.read_text(encoding='utf-8')), 'unexpected declaration in '+name)
        shutil.copyfile(source,root/source.name)
        log = root / (name+'.log')
        with log.open('wb') as f:
            try:
                run([tools/'lean','-j1','-o',name+'.olean','./'+source.name],
                    root, name, env, output=f)
            except subprocess.CalledProcessError:
                f.flush()
                print(log.read_text(encoding='utf-8'),flush=True)
                raise
        text = log.read_text(encoding='utf-8')
        require('warning:' not in text, text)
    audit = (root/'Audit.log').read_text(encoding='utf-8')
    for name in TARGETS:
        m = re.search(re.escape("'"+name+"' depends on axioms: [")+r'([^\]]*)\]', audit)
        require(m and set(s.strip() for s in m[1].split(','))==AXIOMS,'axiom audit for '+name)
    print(audit, flush=True)
    shutil.copyfile(HERE/'Emit.lean',root/'Emit.lean')
    emitted = root/'emitted.txt'
    with emitted.open('wb') as f:
        run([tools/'lean','-j1','--run','./Emit.lean'],root,'formal set data',env,f)
    check_rows(emitted)
    dump = root/'proof.jsonl'
    with dump.open('wb') as f:
        run([tools/'leanexport','Counterexample','--','TMC.counterexample','TMC.refutation'],
            root, 'theorem export', env, f)
    return dump

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source',action='store_true')
    ap.add_argument('--packages',type=Path,default=HERE/'.lake/packages')
    ap.add_argument('--save-export', type=Path, help='optional new .gz path for a checked rebuild')
    args = ap.parse_args()
    require(not args.save_export or args.source, '--save-export requires --source')
    elan = Path(os.environ.get('ELAN_HOME',str(Path.home()/'.elan')))
    tools = elan/'toolchains'/('leanprover--lean4---v'+VERSION)/'bin'
    if not (tools/'lean').is_file():
        require(shutil.which('lean'), 'Lean '+VERSION+' is required for kernel replay')
        tools = Path(output_of(['lean','--print-prefix'],HERE))/'bin'
    version = output_of([tools/'lean','--version'],HERE)
    print(version,flush=True)
    require(VERSION in version and COMMIT in version, 'install the exact lean-toolchain version')
    with TemporaryDirectory(prefix='torsion-replay-') as temp:
        root = Path(temp)
        env = dict(os.environ)
        # leanexport resolves the toolchain internally by running lean.
        env['PATH'] = str(tools) + os.pathsep + env.get('PATH','')
        env.pop('LEAN_PATH', None)
        if args.source:
            dump = compile_sources(root,args.packages.resolve(),tools,env)
        else:
            dump = root / 'proof.jsonl'
            with gzip.open(EXPORT,'rb') as src, dump.open('wb') as dst:
                shutil.copyfileobj(src,dst)
        inspect_dump(dump)
        print('Uncompressed SHA256',hashlib.sha256(dump.read_bytes()).hexdigest(),flush=True)
        env.pop('LEAN_PATH',None)
        run([tools/'leanchecker','--from-export',dump.name],root,'empty-kernel replay',env)
        if args.save_export:
            with args.save_export.open('xb') as f:
                with gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0,compresslevel=7) as dst:
                    with dump.open('rb') as src:
                        shutil.copyfileobj(src,dst)
        print('PASS. Both requested theorems checked.',flush=True)

if __name__=='__main__':
    main()
