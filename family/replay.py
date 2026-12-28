"""Offline deterministic checks. Python 3.10+ and a C++17 compiler."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile
import shutil

here=Path(__file__).resolve().parent
def run(args, cwd, reject=None):
    p=subprocess.run(args,cwd=cwd,text=True,capture_output=True,timeout=120)
    if reject:
        if p.returncode==0 or reject not in p.stderr:
            raise RuntimeError('unexpected negative control: '+p.stdout+p.stderr)
        print('rejected:',reject)
    else:
        if p.returncode: raise RuntimeError(p.stderr)
        print(p.stdout,end='')

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--cxx',default='c++')
    args=parser.parse_args()
    py=[sys.executable,'-I','-S','-B','orbits.py']
    with tempfile.TemporaryDirectory() as temp:
        d=Path(temp)
        for name in ('check.cpp','orbits.py','representatives.txt'):
            shutil.copyfile(here/name,d/name)
        run(py,d)
        def compile_and_test(reject=None):
            run([args.cxx,'-O3','-std=c++17','-Wall','-Wextra','-pedantic','check.cpp','-o','test'],d)
            run([d/'test','representatives.txt'],d,reject)
        compile_and_test()
        f=d/'representatives.txt'
        rows=f.read_text('ascii').splitlines()
        f.write_text('\n'.join(rows[:-1])+'\n','ascii')
        run(py,d,'representatives')
        run([d/'test',f],d,'class counts')
        f.write_text('\n'.join(rows[:-1]+[rows[-2]])+'\n','ascii')
        run([d/'test',f],d,'duplicate profile')
        shutil.copyfile(here/f.name,f)
        src=d/'check.cpp'
        text=src.read_text('ascii')
        if text.count('1,1,0,1,2,-1,0,-1')!=1: raise RuntimeError('switch not found')
        src.write_text(text.replace('1,1,0,1,2,-1,0,-1','1,1,0,1,1,-1,0,-1'),'ascii')
        compile_and_test('nonbinary switch')
        p=d/'orbits.py'
        text=p.read_text('ascii')
        if text.count('confirm(transport(prof,ref),u,sum(tr))')!=1: raise RuntimeError('map test not found')
        p.write_text(text.replace('confirm(transport(prof,ref),u,sum(tr))','confirm(transport(prof,ref),u,sum(tr)^1)'),'ascii')
        run(py,d,'ValueError: transport')
    print('PASS: orbit enumeration, direct counts and negative controls')
if __name__=='__main__': main()
