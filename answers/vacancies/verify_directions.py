"""Check the two directions of the vacancy question against the first report.

Assumes this directory is inside the complete reader distribution.
Only Mathlib and the pinned Lean binaries are needed from outside it.
Use --range-only to inspect the two predicates and their quantifiers
without importing any of the hard-square proofs.
"""
from pathlib import Path
import argparse, hashlib, os, re, subprocess, sys, tempfile, time
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
FIRST = HERE.parents[1] / "first-report"
sys.path.insert(0, str(FIRST))
import check_questions as first
from audit_export import audit, need, require_kernel

RANGE = ["vacancy_count", "monotone_budget", "same_sufficient_question", "six_by_six"]
RESULT = ["same_map", "twelve_squares", "not_necessary",
          "not_both_directions", "thirteen_squares", "thirteen_iff"]

SHIFT = ["translate_test", "same_inclusion", "same_question"]
PRINTED = ["printed_twelve", "printed_counterexample", "printed_sufficiency_iff"]

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bin", type=Path, required=True, help="pinned Lean bin directory")
    ap.add_argument("--packages", type=Path, required=True, help="prebuilt .lake/packages")
    ap.add_argument("--range-only", action="store_true")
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
    targets = ["VacancyReading." + key for key in (RANGE+SHIFT if args.range_only else RANGE+SHIFT+RESULT+PRINTED)]
    files = {} if args.range_only else first.sources("answers", False)
    reading = ["VacancyRange","ShiftedCoordinates"] + ([] if args.range_only else ["ConverseExample","PrintedAnswer"])
    for name in reading:
        data = (HERE/(name+'.lean')).read_bytes()
        need(name not in files and not first.DEFENDER.search(data.decode('utf8')), name)
        if name == 'VacancyRange':
            imports = re.findall(r'(?m)^import (\S+)', data.decode('utf8'))
            need(imports and all(v.startswith('Mathlib.') for v in imports), 'initial statements')
        print(name,hashlib.sha256(data).hexdigest(),flush=True)
        files[name] = data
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
    last = 'ShiftedCoordinates' if args.range_only else 'PrintedAnswer'
    add(last)
    need((len(queue)==2) == args.range_only, "unexpected dependencies")
    print("Named conclusions",len(targets),"modules",len(queue),flush=True)
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="check-vacancy-") as wd0:
        wd=Path(wd0)
        env=dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join([str(wd),*libs]))
        for name,data in queue.items():
            (wd/(name+'.lean')).write_bytes(data)
            if cache and name not in reading and (cache/(name+'.olean')).is_file():
                need((cache/(name+'.lean')).read_bytes()==data,"reused source "+name)
                (wd/(name+'.olean')).write_bytes((cache/(name+'.olean')).read_bytes())
                print("Reused from the specified local build",name,flush=True)
                continue
            r=first.lean(tools, wd, name, env)
            if name in reading or r.returncode:
                print(r.stdout,flush=True)
            need(not r.returncode and not re.search('sorryAx|ofReduceBool|warning:',r.stdout),name)
            print("Checked",name,flush=True)
        print('LEAN PASS',round(time.monotonic()-start,2),flush=True)
        if not args.range_only:
            failures=[
              'example : ¬ Sufficient ℤ := not_necessary ℤ',
              'example : Comparison ℤ 4 4 13 1 := (twelve_squares ℤ).2.2.2',
              'example : Sufficient ℤ := same_sufficient_question ℤ',
            ]
            (wd/'WrongDirection.lean').write_text(
                'import PrintedAnswer\nopen VacancyReading\n'+'\n'.join(failures)+'\n',encoding='utf8')
            r=first.lean(tools, wd, 'WrongDirection', env)
            at=re.findall(r'WrongDirection\.lean:(\d+):\d+: error',r.stdout)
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
