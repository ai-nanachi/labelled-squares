"""Reconstruct the checkable hints for the nine small-radius exclusions.
Every offered move, every terminal alternative, and the complete
domain of each table are checked in Lean. No output of this file is
accepted as a theorem. Python 3.10+, standard library only.
"""
from collections import defaultdict,deque,Counter
from itertools import combinations
from pathlib import Path
from random import Random
import sys, json, hashlib

R=Path(__file__).resolve().parents[1]/"src"
V=range(16)
DATA=[((0,1,2),5),((0,1,3),5),((0,1,4),5),((0,1,15),7),((0,2,5),5),
      ((0,2,6),5),((0,3,12),8),((0,5,15),7),((0,6,15),7)]
DIRECTIONS=(-4,-1,1,4)
E=[(a,b) for a in V for b in V if abs(a%4-b%4)+abs(a//4-b//4)==1]
M=18446744073709551629
def need(k,m):
    if not k:raise ValueError(m)
def number(e):
    a,b=e
    return 16*DIRECTIONS.index(b-a)+a
def rev(w):return tuple((b,a) for a,b in w[::-1])
def dis(e,m):return e[0] not in m and e[1] not in m
def ok(p,m):
    for e in reversed(p):
        if not dis(e,m):return m!=e[::-1]
        if e>m:return False
    return True
def last(p):
    ans=set()
    touched=set()
    for e in reversed(p):
        if touched.isdisjoint(e):ans.add(e)
        touched.update(e)
    return ans
def masks():
    a=b=0
    for e in E:
        for f in E:
            k=(1<<(64*number(e)+number(f)))
            if dis(e,f):
                if e<=f:a|=k
            elif f!=e[::-1]: b|=k
    return a,b
def packed(H):
    return sum(i<<(4*i) for i in V if i not in H)
def empty(H):
    return sum(1<<i for i in H)
def start(H):
    return (packed(H),empty(H),2**64-1,())
def layers(H,bound):
    L={0:[start(H)]}
    for k in range(1,bound+1):
        A=L[k]=[]
        for b,h,s,p in L[k-1]:
            for e in E:
                i,j=e
                if not (h>>j)&1 or (h>>i)&1 or not ok(p,e):continue
                cell=(b>>(4*i))&15
                need(cell and (b>>(4*j))&15==0,'labels')
                bb=b^cell<<(4*i)^cell<<(4*j)
                hh=h^(1<<i)^(1<<j)
                A.append((bb,hh,0,p+(e,)))
    return L
def ray(H,w):
    # One ordered pair suffices. Integer ray count agrees with turns.
    N=[i for i in V if i not in H]
    def trace(i):
        p=[i]
        for a,b in w:p.append(b if a==p[-1] else p[-1])
        need(i==p[-1],'pure endpoint')
        return p
    t={i:trace(i) for i in N}
    for a,b in combinations(N,2):
        f=0
        for x,y,u,v in zip(t[a],t[b],t[a][1:],t[b][1:]):
            if x%4>y%4:
                f+=int(x//4<=y//4 and u//4>v//4)-int(x//4>y//4 and u//4<=v//4)
        if f:return a,b
    return None

def rotate(w,n):
    return w[n:]+w[:n]
def shorten(w):
    cuts=[]
    while len(w)>=8:
        for k in range(len(w)):
            z=rotate(w,k)
            i=next((i for i,e in enumerate(z[1:],1) if not dis(e,z[0])),None)
            if i is not None and z[i]==z[0][::-1]:
                cuts.append(k)
                w=z[1:i]+z[i+1:]
                break
        else:break
    return w,cuts
def orbit(w):
    for i in range(2):
        for a in range(4):
            op=[True]*i+[False,True]*a
            def tr(x):
                for r in op:x=x^3 if r else 4*(x%4)+x//4
                return x
            for j in (False,True):
                v=rev(w) if j else w
                v=tuple((tr(x),tr(y)) for x,y in v)
                for k in range(len(v)):
                    yield rotate(v,k),op,j,k

def fmt(xs):
    return '['+','.join(str(x).lower() for x in xs)+']'
def literal(w):
    return '['+','.join('(%d,%d)'%(i,j) for i,j in w)+']'
def hintcode(w):
    t=0
    for a,b in w:t=256*t+16*a+b
    return 'unpack %d 0x%x'%(len(w),t)
class Models:
    def __init__(self):
        self.tests=[]
        self.counters=Counter()
    def why(self,H,p,q):
        w=p+rev(q)
        t=ray(H,w)
        if t:
            self.counters['ray']+=1
            return '.ray %d %d'%t
        u,cuts=shorten(w)
        if len(u)<8:
            self.counters['small']+=1
            return '.short '+fmt(cuts)
        v,op,r,k=min(orbit(u))
        if v not in self.tests:self.tests.append(v)
        self.counters['model'+str(len(u))]+=1
        return '.model %s %s %s %d'%(fmt(cuts),fmt(op),str(r).lower(),k)
    def bucket(self,H,paths):
        return '['+', '.join('('+hintcode(p)+',['+','.join(self.why(H,p,q)
                        for q in paths[i+1:])+'])' for i,p in enumerate(paths))+']'
    def directory(self,H,L):
        outs=defaultdict(list)
        for b,h,s,p in L:outs[b].append(p)
        values={}
        buckets=[]
        for key,ps in sorted(outs.items()):
            shared=set.intersection(*(last(p) for p in ps))
            if shared:
                m=ps[0][-1] if ps[0][-1] in shared else min(shared)
                values[key]=number(m)
            else:
                values[key]=64+len(buckets)
                buckets.append(self.bucket(H,ps))
        return sheet(values),buckets

def sheet(values):
    # This is an interpolation problem on a finite set. Assign a vector
    # of words with nine bits each, peel singleton columns, solve backwards.
    n=(len(values)*5+10)//11+11
    need(max(values.values())<512,'tag size')
    rng=Random(len(values))
    for trial in range(100):
        ks=[rng.randrange(1,M) for i in range(3)]
        row={x:tuple(i*n+(x*k%M)%n for i,k in enumerate(ks)) for x in values}
        columns=[set() for _ in range(3*n)]
        for x,items in row.items():
            for j in items:columns[j].add(x)
        todo=deque(i for i,c in enumerate(columns) if len(c)==1)
        steps=[]
        while todo:
            i=todo.popleft()
            if not columns[i]:continue
            x=next(iter(columns[i]))
            steps.append((i,x))
            for j in row[x]:
                columns[j].remove(x)
                if len(columns[j])==1:todo.append(j)
        if len(steps)!=len(row):continue
        v=[0]*(3*n)
        for i,x in reversed(steps):
            a,b,c=row[x]
            v[i]=values[x]^v[a]^v[b]^v[c]
        table=[sum(v[n*t+j]<<(9*j) for j in range(n)) for t in range(3)]
        for x,q in values.items():
            v0=0
            for j,k in enumerate(ks):v0^=table[j]>>(9*(x*k%M%n))
            need(v0&511==q,'bad hint')
        return (n,*ks,*table)
    raise ValueError('no table')

def sheets(H,d,L,models):
    entries=[]
    nstates=[]
    for k in range(d,4,-1):
        data,buckets=models.directory(H,L[k])
        nstates.append((len(L[k]),len(buckets)))
        entries.append('⟨'+','.join(map(str,data[:4]))+',\n  '+',\n  '.join(hex(x) for x in data[4:])+',\n  [\n    '+',\n    '.join(buckets)+']⟩')
    return entries,nstates

def checked(name,s):
    f=R/(name+'.lean')
    need(f.read_text('utf8')==s,'regenerated data differ in '+name)
    return len(s.encode('utf8'))

def prepare():
    C=Models()
    info=[]
    for index,(H,d) in enumerate(DATA):
        L=layers(H,d)
        a,v=sheets(H,d,L,C)
        info.append((a,L))
        print(index,H,d,v,flush=True)
    print('Distinct irreducible tests',len(C.tests),dict(C.counters))
    s="""/- The residual comparison loops after shortening and taking
   square-board symmetries. The scalar test is checked on each. -/
import Tickets
namespace FourByFour.Fence
def samples : List Schedule.Script := [
  """+',\n  '.join(literal(w) for w in C.tests)+']\n\n'
    s+='set_option maxRecDepth 20000\nset_option maxHeartbeats 12000000\n'
    for i,w in enumerate(C.tests):
        s+='theorem sample%d : neutral %s=true := by decide +kernel\n'%(i,literal(w))
    s+='\ntheorem models_pass : samples.all neutral=true := by\n'
    s+='  simp only [samples,List.all_cons,'+','.join('sample%d'%j for j in range(len(C.tests)))+',List.all_nil,Bool.and_self]\n'
    s+='\n#print axioms models_pass\nend FourByFour.Fence\n'
    checked('Samples',s)
    return info



def snapshots(i,L):
    H,d=DATA[i]
    # The integer masks are evaluated on all sixty-four codes, including
    # those which never represent legal moves at the boundary.
    def edge(t):
        a=t%16
        return a,max(0,a+DIRECTIONS[t//16])
    mask=[]
    for j in range(64):
        e=edge(j)
        a=b=0
        for k in range(64):
            m=edge(k)
            if dis(e,m):
                if 16*e[0]+e[1]<=16*m[0]+m[1]:a|=1<<k
            elif m!=e[::-1]:b|=1<<k
        mask.append((a,b))
    cut=2 if d==7 else 3
    nodes=[]
    for j,(b,h,_,p) in enumerate(sorted(L[cut],key=lambda v:tuple(-number(e) for e in v[3]))):
        flags=2**64-1
        for m in p:
            a,x=mask[number(m)]
            flags=(flags & a)|x
        nodes.append('def n%d : Node := ⟨%d,%s,%s,%s,%s⟩'%(j,d-cut,hex(b),hex(h),hex(flags),hintcode(p)))
    f='def beginNode : Node := ⟨depth,seed,holes,allMask,[]⟩\n'
    f+='\n'.join(nodes)+'\n\n'
    f+='theorem parts : openNodes depth %d beginNode=['%cut+','.join('n%d'%j for j in range(len(nodes)))+'] := by decide +kernel\n\n'
    for j in range(len(nodes)):
        f+='theorem portion%d : passes depth pages n%d=true := by decide +kernel\n'%(j,j)
    f+="""
theorem stops : search (gate depth pages) depth seed holes allMask []=true := by
  change passes depth pages beginNode=true
  apply join_front (k:=%d)
  rw [parts]
  simp only [List.all_cons,List.all_nil,Bool.and_self,
    """%cut+',\n    '.join(','.join('portion%d'%j for j in range(j0,min(len(nodes),j0+8))) for j0 in range(0,len(nodes),8))+']\n\n'
    return f

def emit(i,entries,L):
    H,d=DATA[i]
    mod='Summit%d'%i
    tag='R%d'%i
    key=fmt(H)
    first='0x%x'%packed(H)
    mask='0x%x'%empty(H)
    x="""/- Vacancy triple %s. Nine-bit hints select an exposed slide or
   an explicit set of alternatives. The proof checks all reachable
   normalized words, regardless of how these integers were chosen. -/
import Atlas
import TileFields
import Samples
namespace FourByFour.Fence.%s
open Schedule
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

def root : Board := %s
def seed : Nat := %s
def holes : Nat := %s
def depth : Nat := %d

theorem outside : root∉keys := by decide +kernel
theorem actual : initOK root seed holes=true := by decide +kernel

"""%(key,tag,key,first,mask,d)
    for j,page in enumerate(entries):
        x+='def page%d : Sheet := %s\n\n'%(j,page)
    x+='def pages := ['+','.join('page%d'%k for k in range(len(entries)))+']\n\n'
    x+='theorem buckets : pages.all (fun t => t.exceptions.all (cert root samples))=true := by decide +kernel\n\n'
    if d>5:
        x=x.replace('import Samples','import Samples\nimport Blocks')
        x+=snapshots(i,L)
    else:
        x+='theorem stops : search (gate depth pages) depth seed holes allMask []=true := by decide +kernel\n\n'
    x+='#print axioms buckets\n#print axioms stops\nend FourByFour.Fence.'+tag+'\n'
    print('bytes',mod,checked(mod,x))

def main(args):
    info=prepare()
    for i in (map(int,args) if args else range(len(DATA))):emit(i,*info[i])
    print('Literal Lean hint data regenerated and compared without writes PASS')
if __name__=='__main__':main(sys.argv[1:])
