"""A second census and coordinate check, using occupied sites and
ordinary tuple manipulations. No kernel, rewriting tapes or solvers.

The sign test expands products directly in the Clifford algebra over
F3 with negative metric on the b axes. A dictionary stores coefficients
of increasing monomials. The Pin.lean section of Independent.lean instead implements b_i
as a product of two operators and checks only local operations.
"""
from itertools import combinations
from pathlib import Path
import re
from geometry import word, check, rev

ROOT=Path(__file__).resolve().parents[1]
SNAKE=(0,1,2,3,7,6,5,4,8,9,10,11,15,14,13,12)
SITES=frozenset(SNAKE)
ID=(0,1,2,3,4,5,6,7,8,9,10,11,12,13)


def table(n):
    src=(ROOT/'src'/'StripCore.lean').read_text(encoding='utf-8')
    def raw(label):
        t=src.split('def '+label+str(n)+' : ',1)[1].split(':= [',1)[1]
        return t.split(']',1)[0]
    return ([int(i) for i in raw('keys').split(',')],
            [tuple(int(i) for i in v.split(',')) for v in re.findall(r'\(([\d,]+)\)',raw('cells'))])


def slides(n):
    out={}
    for subset in combinations(SNAKE,n):
        occ=set(subset)
        for i in sorted(occ):
            if i>=12 or i+4 in occ:
                continue
            target=(occ-{i})|{i+4}
            p=subset.index(i)+1
            q=tuple(k for k in SNAKE if k in target).index(i+4)+1
            check(p<=q,'direction')
            out[frozenset(occ),i]=(i//4,p,q)
    return out


def identify(n):
    arcs=slides(n)
    chart=sorted({(g,p,q) for (g,p,q) in arcs.values() if p!=q})
    names={(g,p,q):(256*g+16*p+q if n==12 else k)
           for k,(g,p,q) in enumerate(chart,1)}
    def number(B,i):
        return names.get(arcs[B,i],0)
    result=set()
    count=0
    for B,i in arcs:
        for j in range(i+1,12):
            if (B,j) not in arcs:
                continue
            count+=1
            row=(number(B,i),number((B-{i})|{i+4},j),number(B,j),number((B-{j})|{j+4},i))
            if tuple(filter(None,row[:2]))!=tuple(filter(None,row[2:])):
                result.add(row)
    check(count=={12:3828,13:696}[n],'number of pairs of descents')
    check(sorted(names.values())==table(n)[0],'keys')
    check(sorted(result)==table(n)[1],'exact catalogue comparison')
    if n==13:
        p=(ROOT/'src'/'GroupResult.lean').read_text(encoding='utf-8')
        s=p.split('def positions',1)[1].split(':= [',1)[1].split(']',1)[0]
        saved=[(int(a),int(b)) for a,b in re.findall(r'\((\d+),(\d+)\)',s)]
        check(saved==[(p,q) for g,p,q in chart],'rank letter order')
    return {i:key for key,i in names.items()}, sorted(result), number


def trace(n,spec,w):
    names=list(range(n+1))
    charges={}
    for k in w:
        if not k:
            continue
        g,p,q=spec[abs(k)]
        if k<0:
            names.insert(p,names.pop(q))
        i=names[p]
        for j in names[p+1:q+1]:
            u=(j,i) if g==1 else (i,j)
            charges[u]=charges.get(u,0)+(1 if (k>0)!=(g==1) else -1)
        if k>0:
            names.insert(q,names.pop(p))
    return tuple(names),{k:v for k,v in charges.items() if v}


def clifford(spec,w,wrong=False):
    poly={0:1}
    for k in w:
        if not k:
            continue
        g,p,q=spec[abs(k)]
        d=q-p
        invert=(d%4==2) ^ (g==1 and d%2==1)
        if wrong and abs(k)==1:
            invert=not invert
        if invert:
            poly={m:-a for m,a in poly.items()}
        for i in (range(p,q) if k>0 else range(q-1,p-1,-1)):
            temp={}
            for m,t in poly.items():
                for j,eta in ((i,1),(i+1,-1)):
                    # Reverse higher axes in sorting the product.
                    # An equal axis contributes another minus sign.
                    u=m^(1<<j)
                    s=(-1)**((m>>j).bit_count())
                    temp[u]=(temp.get(u,0)+t*eta*s)%3
            poly={m:a if a==1 else -1 for m,a in temp.items() if a}
    return poly


def witness(record,start,steps):
    # Slide-by-slide translation and a completely separate site trace.
    B=frozenset(start)
    word(B,steps)
    out=[]
    for i,j in steps:
        C=(B-{i})|{j}
        if j-i==4:
            out.append(record(B,i))
        elif i-j==4:
            out.append(-record(C,j))
        B=C
    check(B==start,'closed base')
    return tuple(filter(None,out))


def pair_test():
    # Potential for the geometric positive-ray convention, Appendix D.
    order={x:i for i,x in enumerate(SNAKE)}
    def height(x,y):
        return int(x//4>y//4 or (x//4==y//4 and x//4%2==1 and x%4<y%4))
    def across(x,y,u,v):
        return int(x%4>y%4)*(int(u//4>v//4)-int(x//4>y//4))
    tally=0
    for x in SITES:
        for u in SITES:
            if abs(x//4-u//4)+abs(x%4-u%4)!=1:
                continue
            lo,hi=sorted((order[x],order[u]))
            gap=min(x,u)//4
            for y in SITES-{x,u}:
                k=(1 if order[x]<order[u] else -1)*int(lo<order[y]<hi)
                for a,b,c,d,q in ((x,y,u,y,k if gap!=1 else 0),(y,x,y,u,-k if gap==1 else 0)):
                    check(height(c,d)-height(a,b)==across(a,b,c,d)+q,'potential')
                    tally+=1
    check(tally==1344,'ordered pair count')
    print(tally,'ordered pair moves agree with the ray rule')


def check_all():
    pair_test()
    for n in (12,13):
        spec,rows,record=identify(n)
        for a,b,c,d in rows:
            w=(a,b,-d,-c)
            check(trace(n,spec,w)==(ID[:n+1],{}),'array equality')
            if n==13:
                check(clifford(spec,w)=={0:1},'pin relation')
        slots={12:{0,1,6,7},13:{4,5,6}}[n]
        cells=SITES-slots
        A=[(1,5),(0,1),(5,4),(4,0)] if n==13 else [(2,6),(3,2),(6,7),(7,3)]
        T=witness(record,cells,A)
        check(T==((8,-3) if n==13 else (18,)),'corner word')
        hit=1 if n==12 else -1
        check(trace(n,spec,T+T)==(ID[:n+1],{(1,2):hit,(2,1):hit}),'calibration')
        print(n,'tiles,',len(spec),'letters,',len(rows),'laws, calibrated corner',T)
        if n==12:
            continue
        B=[(10,6),(9,10),(6,5),(5,9)]
        loop=A+B+rev(A)+rev(B)
        W=witness(record,cells,loop)
        check(W==(8,-3,-22,21,3,-8,-21,22),'translated loop')
        check(trace(n,spec,W)==(ID,{}),'zero array')
        for w,sgn in ((T+T,1),((23,-18,23,-18),1),((21,-25,26,-21,-26,25),-1),(W,-1)):
            check(clifford(spec,w)=={0:sgn},'calibration of sign')
        check(any(clifford(spec,(a,b,-d,-c),True)!={0:1}
                  for a,b,c,d in rows),'altered rank lift escaped detection')
        print('Direct F3 expansions agree. A deliberately altered sign failed the cell test.')
    print('FULL TABLES AND CROSSED COORDINATES PASS')


if __name__=='__main__':
    check_all()
