"""Interface manifest for LeanExport 3.1.0 JSONL.

Reachability starts from the exact types of the selected statements. Walk
all referenced definitions, inductive families and recursor rules including
their types, but not theorem proof terms or opaque bodies. Canonicalize IDs
and binder names plus binder implicitness flags, not mathematical constants or reduction rules. This is a
comparison tool. Compiler-generated match helpers and proof auxiliaries
are addressed by contents. Proof auxiliaries include the full type,
while matchers include the type and body. The independent type checker
runs separately.
"""
import json,hashlib,sys,re,gc,argparse
from pathlib import Path
def check(ok,why):
    if not ok:raise ValueError(why)
def digest(x):
    return hashlib.sha256(json.dumps(x,sort_keys=True,ensure_ascii=False,
        separators=(',',':')).encode('utf8')).hexdigest()
def manifest(file,targets):
    names=[()];ls=['base'];expr=[];decl={}
    def add(k,v,family=None):
        n=names[v['name']]
        check(n not in decl,'duplicate '+repr(n))
        check(not v.get('isUnsafe') and v.get('safety','safe')=='safe','safety')
        decl[n]=(k,v,family)
    def push(dst,i,x):
        check(i==len(dst),'non-contiguous export')
        dst.append(x)
    with Path(file).open('rb') as f:
        for raw in f:
            item=json.loads(raw)
            if 'meta' in item:
                check(item['meta']['format']['version']=='3.1.0','format')
                meta=item['meta']['lean']
            elif 'in' in item:
                obj=item.get('str',item.get('num'))
                push(names,item['in'],names[obj['pre']]+(obj.get('str',obj.get('i')),))
            elif 'il' in item:
                i=item.pop('il')
                (k,v),=item.items()
                if k=='param':s=names[v]
                elif k=='succ':s=ls[v]
                elif k in ('max','imax'):s=[ls[a] for a in v]
                else:raise ValueError(k)
                push(ls,i,(k,s))
            elif 'ie' in item:
                i=item.pop('ie')
                (k,v),=item.items()
                if k=='const':x=(k,v['name'],tuple(v['us']))
                elif k=='app':x=(k,v['fn'],v['arg'])
                elif k=='proj':x=(k,v['typeName'],v['idx'],v['struct'])
                elif k in ('forallE','lam'):x=(k,v['type'],v['body'],v['binderInfo'])
                elif k=='letE':x=(k,v['type'],v['value'],v['body'],v['nondep'])
                elif k=='mdata':x=(k,v['expr'])
                elif k in ('bvar','natVal','strVal','sort'):x=(k,v)
                else:raise ValueError(k)
                push(expr,i,x)
            else:
                (k,v),=item.items()
                if k=='inductive':
                    block=[d['name'] for key in ('types','ctors','recs') for d in v[key]]
                    for field in ('types','ctors','recs'):
                        for d in v[field]:add(field,d,block)
                elif k in ('thm','def','quot','axiom','opaque'):add(k,v)
                else:raise ValueError(k)
    del raw,item
    def build(canonical):
        all_names={};types={}
        used=set();queue=[];cache={};auto={};active=set()
        def ref(n):
            if n in auto:return auto[n]
            stem=str(n[-1]) if len(n) else ''
            if canonical and n and n[0] in ('LabelledSquare','FourByFour') and re.fullmatch(r'_proof_[0-9]+|match_[0-9]+',stem):
                k,v,fam=decl[n]
                check(not fam and k in ('thm','def') and n not in active,'unexpected auto declaration '+str(n))
                check(not any(names[t]!=n for t in v.get('all',[])),'recursive matcher')
                active.add(n)
                row={'kind':k,'type':e(v['type']),'universes':[names[t] for t in v['levelParams']]}
                if k=='def':row['value']=e(v['value'])
                active.remove(n)
                auto[n]=('@checked-auxiliary',digest(row))
                return auto[n]
            if n not in used:used.add(n);queue.append(n)
            return n
        def e(i):
            if i in cache:return cache[i]
            k,*a=expr[i]
            if k=='const':u=[ref(names[a[0]]),[ls[t] for t in a[1]]]
            elif k=='app':u=[e(a[0]),e(a[1])]
            elif k=='proj':u=[ref(names[a[0]]),a[1],e(a[2])]
            elif k in ('forallE','lam'):u=[e(a[0]),e(a[1])]
            elif k=='letE':u=[e(a[0]),e(a[1]),e(a[2]),a[3]]
            elif k=='sort':u=[ls[a[0]]]
            elif k=='mdata':return e(a[0])
            else:u=a
            result=digest([k,*u])
            cache[i]=result
            return result
        for spelling in targets:
            n=tuple(spelling.split('.'))
            check(decl[n][0]=='thm',spelling)
            ref(n)
        while queue:
            n=queue.pop()
            k,v,block=decl[n]
            if block:
                for other in block:ref(names[other])
            row={'kind':k,'type':e(v['type']),'universes':[names[t] for t in v['levelParams']]}
            if k=='def':row['value']=e(v['value'])
            if k=='quot':row['quot_kind']=v['kind']
            for prop in ('numFields','numParams','numIndices','numNested','isReflexive','isRec',
                         'k','numMotives','numMinors','cidx'):
                if prop in v:row[prop]=v[prop]
            if 'induct' in v:row['induct']=ref(names[v['induct']])
            for prop in ('all','ctors'):
                if prop in v:row[prop]=[ref(names[a]) for a in v[prop]]
            if 'rules' in v:row['rules']=[[ref(names[r['ctor']]),r['nfields'],e(r['rhs'])] for r in v['rules']]
            full_name=json.dumps(n,ensure_ascii=False,separators=(',',':'))
            all_names[full_name]=digest(row)
            if '.'.join(map(str,n)) in targets:types['.'.join(map(str,n))]=row['type']
        check(set(types)==set(targets),'not all statements')
        return {'toolchain':meta,'types':dict(sorted(types.items())),'auto':{'.'.join(n):x[1] for n,x in auto.items()},
                'signature':digest(all_names),'count':len(all_names),'symbols':dict(sorted(all_names.items()))}

    raw_view=build(False)
    named_view=build(True)
    return raw_view,named_view

def file_hash(f):
    z=hashlib.sha256()
    with f.open('rb') as r:
        for b in iter(lambda:r.read(1024*1024),b''):z.update(b)
    return z.hexdigest()

def diff(x,y):
    return sorted(k for k in set(x)|set(y) if x.get(k)!=y.get(k))

def audit(left,right,targets):
    check(left.resolve()!=right.resolve(),'need two distinct export paths')
    check(len(set(targets))==len(targets),'repeated target')
    rows=[]
    for file in [left,right]:
        rows.append(manifest(file,targets))
        gc.collect()
    (ra,a),(rb,b)=rows
    check(a['toolchain']==b['toolchain'],'toolchain mismatch')
    check(set(a['types'])==set(b['types'])==set(targets),'incomplete target set')
    report={'method':'Compare types and reachable definitions at each target. Ignore binder names and implicitness, proof terms and opaque bodies. Use names in the first pass. In the second pass address project-generated match_N and _proof_N auxiliaries by kind, universe parameters, type and definition when present.',
            'targets':len(targets),'lean':a['toolchain'],'compact_sha256':file_hash(left),'split_sha256':file_hash(right)}
    for k,x,y in [('named',ra,rb),('normalized',a,b)]:
        refs=diff(x['symbols'],y['symbols'])
        report[k]={'changed_target_types':diff(x['types'],y['types']),
           'changed_reference_count':len(refs),'changed_reference_examples':refs[:6],
           'compact_auxiliaries':len(x['auto']),'split_auxiliaries':len(y['auto']),
           'compact_symbols':x['count'],'split_symbols':y['count'],
           'compact_interface':x['signature'],'split_interface':y['signature']}
    return report

def main():
    from audit_export import TARGETS
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('compact',type=Path)
    parser.add_argument('split',type=Path)
    args=parser.parse_args()
    sys.setrecursionlimit(60000)
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(120000)
    result=audit(args.compact,args.split,TARGETS)
    print(json.dumps(result,indent=2,ensure_ascii=True),flush=True)
    check(not result['named']['changed_target_types'],'direct statement change')
    check(not result['normalized']['changed_target_types'],'statement change after normalization')
    check(not result['normalized']['changed_reference_count'],'referenced definition change after normalization')
    check(result['normalized']['compact_interface']==result['normalized']['split_interface'],'digest mismatch')

if __name__=='__main__':main()
