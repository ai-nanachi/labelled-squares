"""Independent audit of length-eight cycles. Only the standard library.

This optional enumeration is unnecessary for the Lean minimum-length
theorem. One placement per orbit of the eight isometries of the board
suffices. At a fixed initial placement labels are their starting sites.
Paths are distinguished by the ordered list of eight individual slides.
"""
from pathlib import Path
from itertools import combinations, product
from collections import defaultdict, Counter
import re
from geometry import check,lift,rev,word
from circuits import crossing,frames,xy,START

V=tuple(range(16))
ADJ={a:tuple(b for b in V if abs(a%4-b%4)+abs(a//4-b//4)==1) for a in V}
STEER=[(1,5),(5,6),(9,5),(5,4),(6,5),(5,1),(4,5),(5,9)]
ALL=set(V)

def isometries(H):
    S=set()
    for sign in (False,True):
        T=frozenset(i^3 if sign else i for i in H)
        for _ in range(4):
            S.add(tuple(sorted(T)))
            T=frozenset((3-i%4)*4+i//4 for i in T)
    return S

def arm_assignments():
    """Predicted anchored cycles with a choice of orientation and starting time."""
    out=set()
    for c in (5,6,9,10):
        star=(c-4,c+1,c+4,c-1)
        for turn in (1,3):
            a,b=star[0],star[turn]
            d,e=star[2],star[(turn+2)%4]
            w=((a,c),(c,b),(d,c),(c,e),(b,c),(c,a),(e,c),(c,d))
            for t in (w,tuple(rev(w))):
                for cut in range(8):
                    p=t[cut:]+t[:cut]
                    # All five sites are used. At their first incident
                    # moves exactly the destinations are initially empty.
                    touched=set()
                    holes=[]
                    for i,j in p:
                        if j not in touched:holes.append(j)
                        touched.update((i,j))
                    check(len(holes)==3,'arm count')
                    out.add((tuple(sorted(holes)),p))
    return out

def halves(H):
    """Return all geodesic half-paths of length four by labelled endpoint."""
    home=bytes(i if i not in H else 16 for i in V)
    seen={home}
    live={home:[()]}
    for _ in range(4):
        nxt=defaultdict(list)
        for b,paths in live.items():
            for j,y in enumerate(b):
                if y!=16:continue
                for i in ADJ[j]:
                    if b[i]==16:continue
                    bb=bytearray(b)
                    bb[i],bb[j]=bb[j],bb[i]
                    t=bytes(bb)
                    if t not in seen:
                        nxt[t].extend(p+((i,j),) for p in paths)
        seen.update(nxt)
        live=nxt
    return live

def commute_reduce(w):
    # Backtrack across disjoint slides only.
    stack=[]
    for a,b in w:
        for i in range(len(stack)-1,-1,-1):
            u,v=stack[i]
            if a in (u,v) or b in (u,v):
                if (a,b)==(v,u):stack.pop(i)
                else:stack.append((a,b))
                break
        else:stack.append((a,b))
    return stack

def directions(H,w):
    occ={i:i for i in V if i not in H}
    charge=Counter()
    for u,v in w:
        i=occ.pop(u)
        if u%4==v%4:
            for j,t in occ.items():
                if i<t and u%4>j%4:
                    charge[i,t]+=int(u//4<=j//4<v//4)-int(v//4<=j//4<u//4)
                if t<i and j%4>u%4:
                    charge[t,i]+=int(u//4>=j//4>v//4)-int(v//4>=j//4>u//4)
        check(v not in occ,'collision')
        occ[v]=i
    check(all(i==key for i,key in occ.items()),'closed labels')
    return tuple(sorted((a,b) for a,b in charge.items() if b))

def spin_sign(w):
    # Compare the scalar component of the cube with the full integral
    # Clifford product on the square root of two scale.
    P=lift(w)
    scale=1<<(len(w)//2)
    a=P.get(0,0)
    check(all(m.bit_count()==2 for m in P if m),'end support')
    check(sum(v*v for v in P.values())==scale**2,'norm')
    # We compute the entire cube as well.
    v=lift(w*3)
    check(v=={0:scale**3} or v=={0:-(scale**3)},'central cube')
    check(v[0]==4*a**3-3*a*scale**2,'scalar check')
    return 1 if v[0]>0 else -1

def orbit(w):
    out=set()
    for flip in (0,3):
        k=[a^flip for a in range(16)]
        for _ in range(4):
            v=tuple((k[i],k[j]) for i,j in w)
            for t in (v,tuple(rev(v))):
                for i in range(8):out.add(t[i:]+t[:i])
            k=[(3-a%4)*4+a//4 for a in k]
    return out

def survey():
    expected=arm_assignments()
    check(len(expected)==128,'predicted class count')
    flip={4:6,6:4}
    other=[(flip.get(i,i),flip.get(j,j)) for i,j in STEER]
    one,two=orbit(STEER),orbit(other)
    check(len(one)==len(two)==64 and not one&two,'two board orbits')
    check(one|two=={w for _,w in expected},'two orbits exhaustive')
    check(lift(other)=={0:8,48:8,80:8,96:8},'second Clifford element')
    check(lift(other*3)=={0:-4096},'other cube')
    print('Two board-symmetry orbits of 64 words. Second lift and cube verified.')
    frequency=Counter(h for h,w in expected)
    data=Counter()
    for h in combinations(V,3):
        starts=[b for b in (5,6,9,10) if set(h)<={b,*ADJ[b]}]
        check(len(starts)<=1,'cross centre not unique')
        if not starts:t='All other triples'
        elif starts[0] not in h:t='Three arms'
        else:
            a,b=[i for i in h if i!=starts[0]]
            t=('Centre and opposite arms' if a+b==2*starts[0] else 'Centre and adjacent arms')
        data[(t,frequency[h])]+=1
    tex=(Path(__file__).resolve().parents[1]/'paper'/'squares.tex').read_text('utf8')
    page=tex.split(r'\sub{Which boards permit eight slides?}',1)[1].split(r'\bottomrule',1)[0]
    check(len(data)==4,'classes')
    for (t,w),n in data.items():
        check(page.count(f'{t} & {n} & {w} & {n*w}'+r'\\')==1,'printed cross count '+t)
    check('All triples & 560 & & 128'+r'\\' in page,'printed total')
    print('Cross occupancy classes and all four printed rows agree')
    out=0
    unique=0
    count=0
    for H in combinations(V,3):
        orb=isometries(H)
        if min(orb)!=H:continue
        unique+=1
        found=set()
        for paths in halves(H).values():
            if len(paths)<2:continue
            # Compare all paths with the same reference. Equal winding
            # differences cancel; opposite multiplicative signs remain.
            reference=tuple(rev(paths[0]))
            buckets=defaultdict(lambda:[[],[]])
            for w in paths:
                x=commute_reduce(w+reference)
                if not x: key,bit=(),0
                else:key,bit=directions(H,x),int(spin_sign(x)<0)
                buckets[key][bit].append(w)
            for a,b in buckets.values():
                for left,right in product(a,b):
                    k=left+tuple(rev(right))
                    check(not directions(H,k) and spin_sign(k)==-1,'direct check')
                    found.add((H,k));found.add((H,tuple(rev(k))))
        check(found=={v for v in expected if v[0]==H},('placement',H,len(found)))
        out+=len(found)*len(orb)
        count+=len(orb)
    check(count==560 and unique==77 and out==128,'representatives')
    # Directly check the entire orbit of the predicted answers.
    for H,w in expected:
        check(not directions(H,w) and spin_sign(list(w))==-1,'cross family')
    print('77 placement orbits, 560 labelled-by-site starts, 128 based oriented words')
    print('All shortest kernel words agree with the two bent pairings of the cross')

def main():
    tex=(Path(__file__).resolve().parents[1]/'paper'/'squares.tex').read_text('utf8')
    page=tex.split(r'\newsec{An obstruction in eight slides}',1)[1].split(r'\img{cross}',1)[0]
    triples=re.findall(r'(\d+)\\to(\d+)\\to(\d+)',page)
    printed=[(int(u),int(v)) for a,b,c in triples for u,v in ((a,b),(b,c))]
    check(printed==STEER,'printed word')
    check(word(set(START),STEER)=={k:k for k in START},'endpoint')
    moves=word({4,5,6},[(v,u) for u,v in STEER])
    check([moves[k] for k in [6,4,5]]==[4,5,6],'vacancy permutation')
    check(not any(crossing(STEER).values()),'windings')
    states=list(frames(STEER))
    for i,j in combinations(START,2):
        check(any(xy(a)[d]<xy(b)[d] and all(xy(p[a])[d]<=xy(p[b])[d] for p in states)
           for a,b in ((i,j),(j,i)) for d in (0,1)),'linear contraction')
    check(lift(STEER)=={0:8,48:-8,80:-8,96:-8},'Clifford element')
    check(lift(STEER*3)=={0:-4096},'cube')
    print('Eight moves, 78 strict initial orders, scalar cube -4096 before normalization')
    survey()

if __name__=='__main__':main()
