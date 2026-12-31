"""Optional numerical controls for the tables printed in the paper.
Uses the standard library on local files only. The formal results
use Lean, with no reliance on the output of this runner.
"""
from pathlib import Path
import subprocess, sys
from hashlib import sha256

HERE=Path(__file__).resolve().parent
TESTS=('verify9','splices','geometry','coordinates','circuits','cross_formula','shortest','intervals',
       'article','transcription','based','radius','solve','rebuild','negative','negative_lengths')
def main():
    for name in TESTS:
        p=HERE/'proofs'/(name+'.py')
        print('Checking',name,sha256(p.read_bytes()).hexdigest(),flush=True)
        subprocess.run([sys.executable,'-B',p],cwd=HERE,check=True)
    print('ARTICLE AND NEGATIVE TESTS PASS')
if __name__=='__main__':main()
