"""Check the criterion for arbitrary abelian coefficients in the complete reader distribution.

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

MODULES = {
    "BinaryPart": ("BinaryPart", ["in_image", "representatives", "Representatives.absorb_iff",
                                  "rank_absorb", "criterion"]),
    "WhichCoefficients": ("CoefficientTest", ["groups", "kernel", "answer", "twelve", "thirteen"]),
}

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bin", type=Path, required=True, help="pinned Lean bin directory")
    ap.add_argument("--packages", type=Path, required=True, help="prebuilt .lake/packages")
    ap.add_argument("--algebra", action="store_true", help="only the group theory, from Mathlib")
    ap.add_argument("--lean-only", action="store_true")
    ap.add_argument("--reuse", type=Path,
        help="optional trusted local build with matching .lean and .olean files")
    ap.add_argument("--keep", type=Path,
        help="retain a clean build in a new directory")
    args = ap.parse_args()
    if args.algebra and args.reuse:
        ap.error("the algebra check uses no existing puzzle files")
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
    targets = []
    files = {} if args.algebra else first.sources("answers", False)
    last = "BinaryPart" if args.algebra else "WhichCoefficients"
    for name,(ns,names) in MODULES.items():
        data=(HERE / (name+".lean")).read_bytes()
        text=data.decode("utf8")
        need(name not in files and not first.DEFENDER.search(text),name)
        need(re.findall(r'(?m)^#print axioms ([\w.]+)',text)==names,"target list "+name)
        deps=re.findall(r'(?m)^import (\S+)',text)
        if name=="BinaryPart":
            need(deps and all(k.startswith("Mathlib.") for k in deps),"algebra imports")
        else:
            need(deps==["BinaryPart","GeometricAnswers"],"connection to square spaces")
        print(name,hashlib.sha256(data).hexdigest(),flush=True)
        files[name]=data
        targets.extend(ns+"."+k for k in names)
        if name==last:
            break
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
    if args.algebra:
        need(set(queue)=={"BinaryPart"},"unexpected dependencies")
    else:
        need({"OpenSquares","PrizeQuestions","Touching","GeometricAnswers","Answers"} <= set(queue), "statement route")
    print("Named conclusions",len(targets),"modules",len(queue),flush=True)
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="check-criterion-") as wd0:
        wd=Path(wd0)
        env=dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join([str(wd),*libs]))
        for name,data in queue.items():
            (wd/(name+'.lean')).write_bytes(data)
            if cache and name not in MODULES and (cache/(name+'.olean')).is_file():
                need((cache/(name+'.lean')).read_bytes()==data,"reused source "+name)
                (wd/(name+'.olean')).write_bytes((cache/(name+'.olean')).read_bytes())
                print("Reused from the specified local build",name,flush=True)
                continue
            r=first.lean(tools, wd, name, env)
            if name in MODULES or r.returncode:
                print(r.stdout,flush=True)
            need(not r.returncode and not re.search('sorryAx|ofReduceBool|warning:',r.stdout),name)
            print("Checked",name,flush=True)
        print('LEAN PASS',round(time.monotonic()-start,2),flush=True)
        if not args.algebra:
            controls = [
                'example : ∀ (A : Type) [AddCommGroup A], OpenSquares.Asked 13 A := twelve',
                'example (A : Type) [AddCommGroup A] : Function.Injective (FourByFourQuestion.onH₁ A 13) ↔ Nontrivial (BinaryPart.C A) := kernel A',
                'example (A : Type) [AddCommGroup A] : (OpenSquares.Asked 12 A ∧ ¬ Function.Injective (FourByFourQuestion.onH₁ A 13)) ↔ BinaryPart.Condition A := answer A',
                'example (A : Type) [AddCommGroup A] : OpenSquares.Asked 13 A ↔ ∀ a : A, ∃ b : A, b+b = a := thirteen A',
            ]
            (wd/'Altered.lean').write_text(
                'import WhichCoefficients\nopen CoefficientTest\n'+'\n'.join(controls)+'\n',encoding='utf8')
            r=first.lean(tools, wd, 'Altered', env)
            at=re.findall(r'Altered\.lean:(\d+):\d+: error',r.stdout)
            need(r.returncode and sorted(at)==['3','4','5','6'] and
                 r.stdout.lower().count('type mismatch')==4,r.stdout[:1900])
            print('Rejected four altered types',flush=True)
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
