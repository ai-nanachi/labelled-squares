"""Link the printed profile, the solver's literal menu and two geometric tests.

No compiler, package manager or interpreter for proof terms is needed.
The parser reads *only* the displayed ground lists in the Lean sources.
"""
from ast import literal_eval
from collections import Counter
from itertools import combinations
from pathlib import Path
import re,json
from geometry import lift,check,rev
from shortest import V,ADJ,arm_assignments,isometries
from based import FORK,approach,positive
from radius import distance,dual

ROOT=Path(__file__).resolve().parents[1]
SRC=ROOT/'src'

def entries(path,name):
    raw=(path.with_suffix('.lean')).read_text('utf8')
    x=re.search(r'^def '+name+r' : List (?:Entry|Plan|Schedule\.Script) := (\[.*?\])\n(?:\n|\Z)',raw,re.S|re.M)
    check(x is not None,'missing list '+name)
    check(re.fullmatch(r'[0-9,()\[\]\s]+',x[1]) is not None,'list alphabet')
    return literal_eval(x[1])

def solutions(src=SRC):
    turns=entries(src/'SolverTable','turns8')
    forks=entries(src/'DoubleFork','routes12')
    start={}
    for H,z in turns+[(v,w) for v,p,w in forks]:
        H=tuple(H)
        check(H not in start,'duplicate circuit key')
        start[H]=tuple(z)
    check(len(turns)==40 and len(forks)==16,'terminal dictionary')
    out={}
    for n in range(10):
        for H,p in entries(src/'Plans','menu%d'%n):
            H=tuple(H)
            check(H not in out,'duplicate vacancy key')
            v=set(H)
            for i,j in p:
                check(i not in v and j in v and i in ADJ[j],'access')
                v.remove(j)
                v.add(i)
            w=start[tuple(sorted(v))]
            out[H]=tuple(p)+w+tuple(rev(p))
    check(set(out)==set(combinations(V,3)),'menu domain')
    return dict(sorted(out.items()))

def line_test(H,w):
    # Track column and row orders at the vertices. Each slide is affine.
    b={i:i for i in V if i not in H}
    seq=[{k:j for j,k in b.items()}]
    for i,j in w:
        check(i in b and j in ADJ[i] and j not in b,'illegal move')
        b[j]=b.pop(i)
        seq.append({k:j for j,k in b.items()})
    check(seq[0]==seq[-1],'end positions')
    def ordered(a,b,d):
        return d(a)<d(b) and all(d(z[a])<=d(z[b]) for z in seq)
    count=0
    for i,j in combinations(seq[0],2):
        check(any(ordered(i,j,f) or ordered(j,i,f)
              for f in (lambda x:x%4,lambda x:x//4)),('unseparated pair',i,j))
        count+=1
    check(count==78,'pairs')
    for z in seq:
        for k,j in z.items():
            check(max(abs(k%4-j%4),abs(k//4-j//4))<=1,'one-unit bound')

def access_cost(H):
    # A cross contains its centre and its four immediate neighbours.
    def d(i,j):return abs(i%4-j%4)+abs(i//4-j//4)
    def add(b):return sum(max(0,d(a,b)-1) for a in H)
    raw=min(map(add,(5,6,9,10)))
    if any(set(H)=={c,*ADJ[c]} for c in (0,3,12,15)):
        check(raw==1,'corner correction')
        return 2
    return raw

def census(witnesses):
    pairs=Counter(H for H,w in arm_assignments())
    check(Counter(pairs.values())=={2:16,4:24},'initial counts')
    for H,w in arm_assignments():line_test(H,w)
    paths=approach()
    special=isometries((0,1,3))|isometries((0,3,5))
    check(len(special)==16,'exceptions')
    freq=Counter()
    reduced=Counter()
    for h,w in witnesses.items():
        d=access_cost(h)
        check(d==len(paths[h][0]),'shortest access')
        check(2*distance(h)==len(w)==8+2*d-2*int(h in special),'distance formula')
        check((len(w)==18)==set(h).issubset({0,3,12,15}),'extreme boards')
        line_test(h,w)
        positive(h,w)
        check(dual(w)==2,'second sign')
        freq[len(w)]+=1
        if h==min(isometries(h)):reduced[len(w)]+=1
    check(sum(freq.values())==560 and sum(reduced.values())==77,'domain')
    return sorted(freq),[freq[k] for k in sorted(freq)],[reduced[k] for k in sorted(freq)]

def printed(tex,counts):
    page=tex.split(r'\label{profile}',1)[1].split(r'\sub{A finite lower bound',1)[0]
    for name,z in zip((r'Minimum $\ell$', 'Vacancy triples','Orbits under the square group'),counts):
        found=page.split(name+' & ',1)[1].split(r'\\',1)[0]
        check(list(map(int,found.split('&')))==z,'displayed row '+name)
    t=page.split(r'\begin{aligned}',1)[1].split(r'\end{aligned}',1)[0]
    a=tuple((int(i),int(j)) for i,j in re.findall(r'(\d+)\\to(\d+)',t))
    check(a==FORK,'printed fork')
    check(lift(a)=={0:32,9:32,33:32,40:32} and lift(a*3)=={0:-262144},'fork sign')
    check(dual(a)==2,'calibration')
    line_test((0,3,5),a)
    line_test((0,1,3),a[1:]+a[:1])

def check_explorer(solutions):
    page=ROOT/'docs'/'index.html'
    check(page.is_file(),'missing explorer')
    f=page.read_text('utf8')
    marker='<script id="solutions" type="application/json">'
    check(f.count(marker)==1,'one data table')
    values=json.loads(f.split(marker,1)[1].split('</script>',1)[0])
    code=lambda t:''.join(format(i,'x') for i in t)
    expected={code(h):''.join(code(edge) for edge in w) for h,w in solutions.items()}
    check(values==expected,'embedded site or move mismatch')
    print('Offline words agree at all 560 initial positions')

def main():
    z=solutions()
    counts=census(z)
    check_explorer(z)
    printed((ROOT/'supplement'/'fixed.tex').read_text('utf8'),counts)
    print('Certified solver data',counts)
    print('560 paths, 43680 pair orders, integer and mod-three signs, tip and side corrections PASS')
    print('128 bent crosses and both cuts of the printed twelve-slide word PASS')

if __name__=='__main__':main()
