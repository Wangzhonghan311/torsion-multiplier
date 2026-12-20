#!/usr/bin/env python3
"""Offline replay with Python 3.10+ and a C++17 compiler.
    python3 -I -S reproduce.py [--faults] [--cxx CXX]
For just the stand-alone certificate, use python3 -I -S verify.py.
For the Lean proof, use python3 -I -S lean/replay.py.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parent

def need(ok, msg):
    if not ok:
        raise ValueError(msg)

def read(name):
    return (ROOT/name).read_bytes()

def integrity():
    for line in read('SHA256SUMS').decode('ascii').splitlines():
        digest, name = line.split('  ',1)
        need(hashlib.sha256(read(name)).hexdigest()==digest, 'file changed: '+name)
    print('Manifest matches all recorded files.',flush=True)

def execute(args, path, capture=False):
    return subprocess.run(args,cwd=path,timeout=600,check=True,
                          stdout=subprocess.PIPE if capture else None).stdout

def compile_cpp(cxx, source, output, folder):
    execute([cxx,'-std=c++17','-pedantic','-O3','-Wall','-Wextra',source,'-o',output],folder)

def run_controls(py, folder):
    actual=json.loads(execute(py+[ROOT/'controls.py','--data'],folder,True))
    need(actual==json.loads(read('data/controls.json')), 'control vectors')
    p,q=actual['positive'],actual['negative']
    need((p['order_U'],p['classical'],p['intersection_counts'])==
         (5,False,{'32':24,'48':720,'64':9,'80':12}), 'control 765')
    need(q['histogram']['2']==21 and all(q[str(p)]['witness']['91']['weights']==[13,7]
         for p in (2,3)), 'control 91')
    print('Controls passed. Order 765 has ord(U)=5. The input on 91 points has 21 twos.',
          flush=True)

def verify_data(folder,py):
    for name, expected in [('D.bin','data/D.bin'),('R.txt','lean/R.txt')]:
        need((folder/('cpp'+name)).read_bytes()==(folder/('py'+name)).read_bytes()==
             read(expected), 'reconstructed data disagree: '+name)
    lean=execute(py+[ROOT/'lean/gaps.py'],folder,True)
    need(lean==read('lean/Input.lean'),'relative exponent tree differs')
    print('The two constructions and the supplied D and R agree byte for byte.',flush=True)

def reject_corruptions(cxx, folder):
    # The replacement leaves all 48 phase counts, the field test and k unchanged.
    # The entire correlation vector still has to be checked.
    original=read('direct.cpp').decode()
    marker='        finite_witness(rows);'
    need(original.count(marker)==1,'witness call')
    fault=r'''        // Fault test. Swap two x3 coordinates in the one hyperplane fiber.
        // This preserves the size and the complete character histogram.
        const int r0=R.front(), c0=(r0+H)%M, k0=r0%3;
        check(bit(rows[c0],k0) && !bit(rows[c0],(k0+1)%3),"missing test pair");
        rows[c0][0]^=(1u<<k0)|(1u<<((k0+1)%3));'''
    path=folder/'mutant.cpp'
    path.write_text(original.replace(marker,fault+'\n'+marker),encoding='utf-8')
    compile_cpp(cxx,path,'mutant',folder)
    result=subprocess.run([folder/'mutant'],cwd=folder,capture_output=True,text=True,timeout=600)
    need(result.returncode==1 and 'F_241: X=52, Y=206, X^48=87, Y^48=98' in result.stdout
         and 'Mismatch at vector index 0, cyclic index 1: 8762365' in result.stderr
         and 'FAIL: difference multiplicity' in result.stderr,'missed a one-point move')
    print('Expected rejection. A one-point move passes the 48-phase witness but changes '
          'the count at (0,1) to 8762365.',flush=True)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cxx',default=os.environ.get('CXX','c++'))
    ap.add_argument('--faults',action='store_true',help='test rejection of a corrupted set')
    args=ap.parse_args()
    integrity()
    py=[sys.executable,'-I','-S','-O']
    with TemporaryDirectory(prefix='difference-set-') as temp:
        folder=Path(temp).resolve()
        run_controls(py,folder)
        execute(py+[ROOT/'verify.py','--rows','pyD.bin','--relative','pyR.txt'],folder)
        compile_cpp(args.cxx,ROOT/'direct.cpp','direct',folder)
        execute([folder/'direct','cppD.bin','cppR.txt'],folder)
        verify_data(folder,py)
        if args.faults:
            reject_corruptions(args.cxx,folder)
        print('PASS. Both exact checks completed.',flush=True)

if __name__=='__main__':
    main()
