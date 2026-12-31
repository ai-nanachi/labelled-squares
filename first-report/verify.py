"""Verify the labelled 12/13 square proofs. Python >=3.10, already-built Lean and Mathlib.
Nothing is downloaded and no Lean objects from this project are reused.
"""
import argparse,hashlib,json,os,re,shutil,subprocess,sys,tempfile,time
from pathlib import Path
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parent
from pack import pack,NAMES,DEFENDER,CORE
from audit_export import need,replay,TARGETS,CORE_TARGETS
LEAN_HASH='0b77e12952ad39077d80d8bd6b66d601f225c321'
MATHLIB_HASH='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def reachable(data,last):
    tree={}
    for filename,b in data.items():
        stem=Path(filename).stem
        deps=re.findall(r'^import (\S+)$',b.decode('utf8'),re.M)
        tree[stem]=[p for p in deps if not p.startswith('Mathlib.') and p!='Init']
    done=set()
    for k,deps in tree.items():
        need(set(deps)<=done,'dependency order for '+k+': '+str(sorted(set(deps)-done)))
        done.add(k)
    seen=set()
    def visit(k):
        if k in seen:return
        need(k in tree,'unavailable import '+k)
        seen.add(k)
        for p in tree[k]:visit(p)
    visit(last)
    need(seen==set(tree),'unreachable audit modules: '+str(sorted(set(tree)-seen)))

def sourcecheck():
    manifest={}
    for line in (ROOT/'SHA256SUMS').read_text('utf8').splitlines():
        digest,filename=line.split('  ',1)
        k=Path(filename)
        need(not k.is_absolute() and '..' not in k.parts and filename not in manifest,filename)
        need(sha(ROOT/k)==digest,'hash '+filename)
        manifest[filename]=digest
    must={'src/'+name+'.lean' for name in NAMES}
    need(must=={x for x in manifest if x.endswith('.lean') and x.startswith('src/')},'source list')
    need(len(set(NAMES))==len(NAMES),'duplicate source')
    generated=pack(ROOT/'src')
    need({'compact/'+k for k in generated}=={x for x in manifest if x.startswith('compact/')},'compact source list')
    for name,data in generated.items():
        need((ROOT/'compact'/name).read_bytes()==data,'generated '+name)
    reachable({f+'.lean':(ROOT/'src'/(f+'.lean')).read_bytes() for f in NAMES},'OneSite')
    reachable(generated,'ShortestPrograms')
    reachable({f+'.lean':(ROOT/'src'/(f+'.lean')).read_bytes() for f in CORE},'UnitColumns')
    reachable({k:d for k,d in generated.items() if k not in ('SchedulesData.lean','AllShapes.lean','LowerData.lean','Distances.lean','ShortestPrograms.lean')},'SharpLength')
    need(len(TARGETS)==len(set(TARGETS)),'duplicate audit target')
    print('Source digests and compact generation OK.',len(NAMES),'files.',flush=True)
    return generated
def packages(folder):
    second=folder/'mathlib'
    if not second.is_dir():raise SystemExit('--packages is the folder containing mathlib and its dependencies')
    if shutil.which('git') and (second/'.git').exists():
        g=subprocess.check_output(['git','-C',second,'rev-parse','HEAD'],text=True).strip()
        need(g==MATHLIB_HASH,'Mathlib checkout '+g)
    return [str(x.resolve()) for x in sorted(folder.glob('*/.lake/build/lib/lean')) if x.is_dir()]
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bin',type=Path,help='directory containing the pinned binaries')
    parser.add_argument('--packages',type=Path,help='existing .lake/packages directory with the built Mathlib')
    parser.add_argument('--split',action='store_true',help='build the small individual source files instead')
    parser.add_argument('--lean-only',action='store_true',help='omit the second kernel')
    parser.add_argument('--sources-only',action='store_true')
    parser.add_argument('--save-export',type=Path,help='preserve a new JSONL export for local inspection')
    parser.add_argument('--core-only',action='store_true',help='stop after the original minimum length and unit columns')
    args=parser.parse_args()
    if args.save_export and (args.lean_only or args.sources_only):parser.error('cannot export in this mode')
    compact=sourcecheck()
    if args.sources_only:return
    if not args.bin:parser.error('supply --bin (see README.md)')
    tool=args.bin.resolve()
    lean=tool/('lean.exe' if os.name=='nt' else 'lean')
    version=subprocess.check_output([lean,'--version'],text=True).strip()
    print(version,flush=True)
    need(LEAN_HASH in version and '4.37.0-rc1' in version,'use the pinned Lean')
    if args.packages:
        libs=packages(args.packages.resolve())
    else:
        libs=[str(Path(x).resolve()) for x in os.environ.get('LEAN_PATH','').split(os.pathsep) if x]
    need(any((Path(x)/'Mathlib/Topology/Path.olean').is_file() for x in libs),'use --packages or set LEAN_PATH for Mathlib first')
    os.environ['LEAN_NUM_THREADS']='1'
    sources=({name+'.lean':(ROOT/'src'/(name+'.lean')).read_bytes() for name in NAMES}
             if args.split else compact)
    if args.core_only:
        allowed={k+'.lean' for k in CORE} if args.split else set(compact)-{'SchedulesData.lean','AllShapes.lean','LowerData.lean','Distances.lean','ShortestPrograms.lean'}
        sources={k:d for k,d in sources.items() if k in allowed}
        targets=CORE_TARGETS
        last='UnitColumns' if args.split else 'SharpLength'
    else:
        targets=TARGETS
        last='OneSite' if args.split else 'ShortestPrograms'
    reachable(sources,last)
    print('Layout',('split' if args.split else 'compact'),len(sources),'modules, entry point',last,flush=True)
    with tempfile.TemporaryDirectory(prefix='labelled-h1-') as tmp:
        wd=Path(tmp).resolve()
        os.environ['LEAN_PATH']=os.pathsep.join([str(wd),*libs])
        start=time.monotonic()
        for name,data in sources.items():
            built=time.monotonic()
            (wd/name).write_bytes(data)
            print('Checking',name,flush=True)
            result=subprocess.run([lean,'-j1','-M4000','-DwarningAsError=true','-o',Path(name).stem+'.olean',name],
                cwd=wd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8',errors='replace')
            print(result.stdout,flush=True)
            need(result.returncode==0 and not re.search(r'sorryAx|ofReduceBool|warning:',result.stdout),name)
            print('built',name,round(time.monotonic()-built,3),flush=True)
        print('LEAN PASS seconds',round(time.monotonic()-start,3),flush=True)
        if not args.lean_only:replay(tool,wd,(args.save_export.resolve() if args.save_export else wd/'proof.jsonl'),targets,last)
        print('TOTAL seconds',round(time.monotonic()-start,3),flush=True)
if __name__=='__main__':main()
