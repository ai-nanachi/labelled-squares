"""Check the binary-sequence example in the complete reader distribution.

By default compile the necessary modules from source in a fresh directory.
Use --reuse only with a local build of the matching first report that you trust.
"""
from pathlib import Path
import argparse, hashlib, os, re, subprocess, sys, tempfile, time
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
FIRST = HERE.parents[1] / "first-report"
sys.path.insert(0, str(FIRST))
import check_questions as first
from audit_export import audit, need, require_kernel

NAMES = ["read_entry", "twice", "abstract_yes", "centres_not_injective"]

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bin", type=Path, required=True, help="pinned Lean bin directory")
    ap.add_argument("--packages", type=Path, required=True, help="prebuilt .lake/packages")
    ap.add_argument("--lean-only", action="store_true")
    ap.add_argument("--reuse", type=Path,
        help="optional trusted local build with matching .lean and .olean files")
    ap.add_argument("--keep", type=Path,
        help="retain a clean build in a new directory")
    args = ap.parse_args()
    if args.keep and args.reuse:
        ap.error("choose one of --keep and --reuse")
    if args.reuse and args.lean_only:
        ap.error("a reused build must pass the second kernel")
    cache = args.reuse.resolve(strict=True) if args.reuse else None
    if args.keep:
        args.keep.mkdir(parents=True, exist_ok=False)
    tools = args.bin.resolve(strict=True)
    libs = first.packages(args.packages.resolve(strict=True))
    exe = lambda name: first.executable(tools, name)
    version = subprocess.check_output([exe('lean'), '--version'], text=True).strip()
    need(first.LEAN_HASH in version and '4.37.0-rc1' in version, 'use the pinned compiler')
    print(version, flush=True)
    targets = ["BinarySequences." + k for k in NAMES]
    files = first.sources("answers", False)
    last = "BinarySequences"
    data = (HERE / (last+".lean")).read_bytes()
    text = data.decode("utf8")
    need(last not in files and not first.DEFENDER.search(text), last)
    need(re.findall(r'(?m)^#print axioms (\w+)', text) == NAMES, "check the named targets")
    need(re.findall(r'(?m)^import (\S+)', text) == ["GeometricAnswers"], "imports")
    print(last, hashlib.sha256(data).hexdigest(), flush=True)
    files[last] = data
    queue, visiting = {}, set()
    def add(key):
        if key in queue or key == 'Init' or key.startswith('Mathlib.'):
            return
        need(key in files and key not in visiting, "missing or cyclic import "+key)
        visiting.add(key)
        for dep in re.findall(r'(?m)^import (\S+)', files[key].decode('utf8')):
            add(dep)
        visiting.remove(key)
        queue[key] = files[key]
    add(last)
    need({"OpenSquares","PrizeQuestions","Touching","GeometricAnswers","Answers"} <= set(queue), "statement route")
    print("Named conclusions",len(targets),"modules",len(queue),flush=True)
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="check-sequences-") as wd0:
        wd=Path(wd0)
        env=dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join([str(wd),*libs]))
        for name,data in queue.items():
            (wd/(name+'.lean')).write_bytes(data)
            if cache and name != last and (cache/(name+'.olean')).is_file():
                need((cache/(name+'.lean')).read_bytes()==data,"reused source "+name)
                (wd/(name+'.olean')).write_bytes((cache/(name+'.olean')).read_bytes())
                print("Reused from the specified local build",name,flush=True)
                continue
            r=first.lean(tools, wd, name, env)
            if name == last or r.returncode:
                print(r.stdout,flush=True)
            need(not r.returncode and not re.search('sorryAx|ofReduceBool|warning:',r.stdout),name)
            print("Checked",name,flush=True)
        print('LEAN PASS',round(time.monotonic()-start,2),flush=True)
        controls = [
            'example : OpenSquares.Asked 13 (ZMod 2) := abstract_yes',
            'example : Function.Injective (FourByFourQuestion.onH₁ A 13) := centres_not_injective',
            'example : ¬ OpenSquares.Asked 13 A := abstract_yes',
        ]
        (wd/'WrongMap.lean').write_text(
            'import BinarySequences\nopen BinarySequences\n'+'\n'.join(controls)+'\n',encoding='utf8')
        r=first.lean(tools, wd, 'WrongMap', env)
        at=re.findall(r'WrongMap\.lean:(\d+):\d+: error',r.stdout)
        need(r.returncode and sorted(at)==['3','4','5'] and
             r.stdout.lower().count('type mismatch')==3,r.stdout[:1800])
        print('Rejected three altered types',flush=True)
        if not args.lean_only:
            dest=wd/'comparison.jsonl'
            with dest.open('xb') as out:
                s=subprocess.run([exe('leanexport'),last,'--',*targets],
                    cwd=wd,env=env,stdout=out,stderr=subprocess.PIPE,check=True)
            need(not s.stderr.strip(),'export diagnostic')
            opaque,expected=audit(dest,targets)
            need(set(opaque)<={'Lean.opaqueId','String.Internal.append'},'opaque declarations')
            r=subprocess.run([exe('lean4lean'),'--import',dest],cwd=wd,env=env,
                stdout=subprocess.PIPE,stderr=subprocess.PIPE,encoding='utf8',errors='replace')
            print(r.stdout,flush=True)
            require_kernel(r,expected)
            print('SECOND KERNEL PASS',flush=True)
        if args.keep:
            for stem,data in queue.items():
                (args.keep/(stem+'.lean')).write_bytes(data)
                (args.keep/(stem+'.olean')).write_bytes((wd/(stem+'.olean')).read_bytes())
    print('TOTAL seconds',round(time.monotonic()-start,2))
if __name__=='__main__':
    main()
