"""Rebuild the reader's questions from source, optionally with the entire paper.
Needs Python >=3.10, Lean, leanexport, Lean4Lean and a prebuilt copy of Mathlib.
No downloads and no previous project build are used.
"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile, time
from pathlib import Path
sys.dont_write_bytecode = True

from verify import packages, LEAN_HASH
from pack import DEFENDER, pack, NAMES
from audit_export import TARGETS, need, audit, require_kernel

ROOT=Path(__file__).resolve().parent
HERE=ROOT/'questions'
QUESTIONS = ['OpenSquares','PrizeQuestions','Touching','Conventions','Coordinates',
             'WithCentres','Answers','Readback','GeometricAnswers','EightSlides',
             'PrescribedStart','StraightGap']
# Only the following imports change between the published source layouts.
BUNDLED = {'Thirteen':'SquaredThirteen','Fields':'FullCentres','LeastSlides':'SharpLength',
           'OneSite':'ShortestPrograms'}
SCOPE = {'definitions':4, 'obstruction':5, 'answers':9, 'star':10,
         'starts':12, 'all':12}
NS = {'Readback':'Readback','Touching':'OpenSquares','GeometricAnswers':'OpenSquares',
      'PrescribedStart':'FourByFourQuestion.Starts','StraightGap':'FourByFourQuestion.Starts'}
PUBLIC = {
    'Touching':'wall_test pair_test fits_iff fits_eq same_question12 same_question13',
    'GeometricAnswers':'integers rationals binary',
    'PrescribedStart':('run_iff pathClass_eq attainable_iff holes_eq distance_eq saving_eq formula_eq '
                  'every_start to_eight worst_triples worst_case'),
    'StraightGap':'gap_along_chord constant_gap interpolate_solver shortest_and_clear',
    'Conventions':'labels_matter diagonal no_target_wall',
    'Coordinates':'gaps recover_corner sameMap integral_obstruction',
    'WithCentres':'square changeDomain iso12_value split_value onto13 injective13',
    'Answers':'integer_answers inclusion_maps rational_maps rational_answers mod_two_maps mod_two_answers integer_coordinates',
    'Readback':'integers rationals binary',
    'EightSlides':'readWord star_eq contracts kernel_of_inclusion no_shorter word_is_star'
}

def select(scope):
    targets=[]
    for key in QUESTIONS[:SCOPE[scope]]:
        namespace=NS.get(key,'FourByFourQuestion')
        targets += [namespace+'.'+name for name in PUBLIC.get(key,'').split()]
    if scope=='all':targets += list(TARGETS)
    need(len(targets)==len(set(targets)),'duplicate requested theorem')
    return targets

def sources(scope,split):
    manifest={}
    for line in (ROOT/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        value,name=line.split('  ',1)
        need(name not in manifest and re.fullmatch('[0-9a-f]{64}',value),'manifest')
        manifest[name]=value
    def load(key):
        data=(ROOT/key).read_bytes()
        need(hashlib.sha256(data).hexdigest()==manifest[key],'source digest '+key)
        return data
    chosen=QUESTIONS[:SCOPE[scope]]
    blobs={}
    if scope!='definitions':
        if split:
            blobs={name:load('src/'+name+'.lean') for name in NAMES}
        else:
            generated=pack(ROOT/'src')
            for filename,value in generated.items():
                need(load('compact/'+filename)==value,'generated '+filename)
                blobs[filename[:-5]]=value
    need(len(chosen)==len(set(chosen)) and not set(chosen)&set(blobs),'project module name collision')
    for stem in chosen:
        s=load('questions/'+stem+'.lean').decode('utf8')
        need(not DEFENDER.search(s),'unexpected token '+stem)
        if not split:
            s=re.sub(r'^import (\w+)$',lambda m:'import '+BUNDLED.get(m[1],m[1]),s,flags=re.M)
        blobs[stem]=s.encode('utf8')
    roots=list(chosen)
    if scope=='all':roots.append('OneSite' if split else 'ShortestPrograms')
    blobs['CheckQuestions']=(''.join('import '+v+'\n' for v in roots)).encode('ascii')
    ordered={}
    active=set()
    def visit(k):
        if k in ordered or k=='Init' or k.startswith('Mathlib.'):return
        need(k in blobs and k not in active,'missing or circular import '+k)
        active.add(k)
        for gem in re.findall(r'^import (\S+)$',blobs[k].decode('utf8'),re.M):visit(gem)
        active.remove(k)
        ordered[k]=blobs[k]
    visit('CheckQuestions')
    if scope=='definitions':
        need(set(ordered)==set(chosen+['CheckQuestions']),'unexpected dependency')
    for stem in ('OpenSquares','PrizeQuestions'):
        im=re.findall(r'^import (\S+)$',ordered[stem].decode('utf8'),re.M)
        need(im and all(k.startswith('Mathlib.') for k in im),'non-Mathlib import in '+stem)
    if scope=='all':need(len(ordered)==len(blobs),'unused project module in full build')
    return ordered

def executable(folder,k):
    return folder/(k+('.exe' if os.name=='nt' else ''))

def second(tool,wd,out,targets,env):
    print('Exporting',len(targets),'theorems.',flush=True)
    with out.open('xb') as f:
        p=subprocess.run([executable(tool,'leanexport'),'CheckQuestions','--',*targets],
                         cwd=wd,env=env,stdout=f,stderr=subprocess.PIPE,check=True)
        need(not p.stderr.strip(),'export diagnostic '+p.stderr.decode('utf8','replace')[:500])
    opaque,expected=audit(out,targets)
    need(set(opaque)<={'Lean.opaqueId','String.Internal.append'},'unexpected opaque declaration')
    r=subprocess.run([executable(tool,'lean4lean'),'--import',out],cwd=wd,env=env,capture_output=True,
                     encoding='utf8',errors='replace')
    print(r.stdout,flush=True)
    if r.stderr:print(r.stderr,flush=True)
    require_kernel(r,expected)
    print('SECOND KERNEL PASS',flush=True)

def lean(tool,folder,name,env):
    return subprocess.run([executable(tool,'lean'),'-j1','-M4000','-DwarningAsError=true',
                  '-o',name+'.olean',name+'.lean'],cwd=folder,env=env,stdout=subprocess.PIPE,
                  stderr=subprocess.STDOUT,encoding='utf8',errors='replace')

def wrong_readings(tool,folder,env):
    """Eight deliberate changes, one file. All must fail at the advertised proof."""
    source=(folder/'Readback.lean').read_text(encoding='utf8')
    prefix=source[source.index('def Asked'):source.index('theorem integers')].strip()
    sheet=['import Answers','open CategoryTheory AlgebraicTopology','namespace NegativeTests']
    expected={}
    for i,(before,after,label) in enumerate([
        ('1 ≤ max','1 < max','exclude contact'),
        ('4 - 1/2','5 - 1/2','widen the box'),
        ('AddCommGrpCat 1','AddCommGrpCat 2','use degree two'),
        ('z : Fin n → ℂ // Function.Injective z','_z : Fin n → ℂ // True','allow repeated points'),
        ('ℤ','ℚ','change coefficients'),
        ('1 ≤ max','1 ≤ min','separate both axes'),
        ('Asked 13','Asked 12','duplicate twelve'),
        ('¬ Asked 13','Asked 13','reverse the second answer')
    ]):
        name='Alternative'+str(i)
        sig=prefix+'\ntheorem response'+str(i)+' : Asked 12 ℤ ∧ ¬ Asked 13 ℤ :='
        need(before in sig,'mutation point '+label)
        sig=sig.replace(before,after).replace('Asked',name)
        sheet.extend(sig.splitlines())
        sheet.append('  FourByFourQuestion.integer_answers')
        expected[len(sheet)]=label
    sheet.append('end NegativeTests')
    (folder/'WrongReadings.lean').write_text('\n'.join(sheet)+'\n',encoding='utf8')
    r=lean(tool,folder,'WrongReadings',env)
    errors=re.findall(r'WrongReadings\.lean:(\d+):\d+: error[^\n]*',r.stdout)
    need(r.returncode!=0 and sorted(map(int,errors))==sorted(expected)
         and r.stdout.lower().count('type mismatch')==len(expected),r.stdout[:2800])
    print('Rejected by type mismatch:',', '.join(expected.values()),flush=True)

def compare(args):
    from compare_layouts import audit as compare_types
    sys.setrecursionlimit(60000)
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(120000)
    result=compare_types(*args.compare,select(args.scope))
    print(json.dumps(result,indent=2))
    need(not result['named']['changed_target_types'],'statement difference')
    n=result['normalized']
    need(not n['changed_target_types'] and not n['changed_reference_count']
         and n['compact_interface']==n['split_interface'],'interface difference')

def run():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--scope',choices=SCOPE,default='answers')
    parser.add_argument('--split',action='store_true',help='build the original individual source files')
    parser.add_argument('--bin',type=Path,help='folder with the pinned Lean tools')
    parser.add_argument('--packages',type=Path,help='built .lake/packages with Mathlib')
    parser.add_argument('--save-export',type=Path,help='save LeanExport results in a new file')
    parser.add_argument('--lean-only',action='store_true',help='do not run export and the second kernel')
    parser.add_argument('--negative',action='store_true',help='reject eight altered statements after the successful build')
    parser.add_argument('--compare',nargs=2,type=Path,metavar=('COMPACT','SPLIT'),help='compare two saved exports')
    parser.add_argument('--plan',action='store_true',help='list the files and targets without invoking Lean')
    args=parser.parse_args()
    if args.compare:
        return compare(args)
    if args.save_export and (args.lean_only or args.save_export.exists()):
        parser.error('an export requires a fresh path and both kernels')
    if args.negative and SCOPE[args.scope] < SCOPE['answers']:
        parser.error('negative controls require the answers, star, starts or all scope')
    items=sources(args.scope,args.split)
    targets=select(args.scope)
    print('Scope',args.scope,'split' if args.split else 'compact',
          len(items)-1,'modules plus entry point.',len(targets),'theorems.',flush=True)
    if args.plan:
        print(' '.join(items));print('\n'.join(targets));return
    if not args.bin or not args.packages:
        parser.error('set --bin and --packages')
    tools=args.bin.resolve()
    version=subprocess.check_output([executable(tools,'lean'),'--version'],text=True).strip()
    need(LEAN_HASH in version and '4.37.0-rc1' in version,'use the pinned compiler')
    libs=packages(args.packages.resolve())
    need(any((Path(p)/'Mathlib/Topology/Path.olean').is_file()for p in libs),'prebuild Mathlib')
    print(version,flush=True)
    start=time.monotonic()
    with tempfile.TemporaryDirectory(prefix='squares-questions-') as tmp:
        wd=Path(tmp).resolve()
        env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join([str(wd),*libs]))
        for stem,data in items.items():
            t=time.monotonic()
            (wd/(stem+'.lean')).write_bytes(data)
            result=lean(tools,wd,stem,env)
            print('Checked',stem,round(time.monotonic()-t,2),flush=True)
            if stem in QUESTIONS or result.returncode:print(result.stdout,flush=True)
            need(result.returncode==0 and not re.search(r'sorryAx|ofReduceBool|warning:',result.stdout),stem)
        print('LEAN PASS seconds',round(time.monotonic()-start,2),flush=True)
        if args.negative:wrong_readings(tools,wd,env)
        if not args.lean_only:
            out=args.save_export.resolve() if args.save_export else wd/'questions.jsonl'
            second(tools,wd,out,targets,env)
        print('TOTAL seconds',round(time.monotonic()-start,2),flush=True)
if __name__=='__main__':run()
