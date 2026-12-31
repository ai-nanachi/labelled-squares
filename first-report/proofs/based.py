"""Fixed-start length audit using full integer pair crossings.

The state of a half path is its ordered endpoint and ALL seventy-eight
integer crossing counts, stored sparsely. One reference path per state
suffices, provided every non-tree transition is checked. See FORMAT.md.
The sign is computed by the real Clifford calculation in geometry.py.
"""
from collections import Counter, deque
from itertools import combinations
from geometry import check, rev, word
from shortest import (V, ADJ, ALL, arm_assignments, commute_reduce, directions,
                      spin_sign, isometries)

FORK=((1,5),(2,1),(6,2),(2,3),(1,2),(5,1),
      (1,0),(2,1),(3,2),(2,6),(1,2),(0,1))

def transforms():
    for flip in (0,3):
        f=[i^flip for i in V]
        for k in range(4):
            yield f
            f=[4*(3-i%4)+i//4 for i in f]

def gap_key(w):
    used=set()
    empty=[]
    for a,b in w:
        if b not in used:empty.append(b)
        used.update((a,b))
    check(len(empty)==3,'initial vacancies')
    return tuple(sorted(empty))

def neighbours(H):
    for b in H:
        for a in ADJ[b]:
            if a not in H:
                yield tuple(sorted((set(H)-{b})|{a})), (a,b)

def approach():
    # A shortest path on unordered triples to any eight-slide start.
    queue=deque()
    data={}
    for H,w in sorted(arm_assignments()):
        if H not in data:
            check(H==gap_key(w),'cross vacancies')
            data[H]=(),w
            queue.append(H)
    while queue:
        H=queue.popleft()
        p,w=data[H]
        for K,(a,b) in neighbours(H):
            if K not in data:
                data[K]=((b,a),)+p,w
                queue.append(K)
    check(set(data)==set(combinations(V,3)),'all triples reached')
    # The root words have length eight. Each edge changes distance by at most one.
    for H,(p,w) in data.items():
        check(len(w)==8 and all(len(p)<=len(data[K][0])+1 for K,m in neighbours(H)),'distance')
    return data

def witnesses():
    data=approach()
    out={H:p+w+tuple(rev(p)) for H,(p,w) in data.items()}
    shorter={}
    for f in transforms():
        for shift in range(12):
            z=FORK[shift:]+FORK[:shift]
            w=tuple((f[a],f[b]) for a,b in z)
            H=gap_key(w)
            if len(out[H])>12:shorter[H]=w
    check(set(shorter)==isometries((0,1,3)) | isometries((0,3,5)),'two exceptional orbits')
    check(all(len(out[H])==14 for H in shorter),'two-step saving')
    out.update(shorter)
    return out

def positive(H,w):
    occ=ALL-set(H)
    check(word(occ,w)=={i:i for i in occ},'labelled endpoint')
    check(not directions(H,w),'all integer windings zero')
    check(spin_sign(list(w))==-1,'negative sign')

def advance(v,s,a,b):
    # Orientation of a pair is fixed by its two starting sites.
    if a//4==b//4:return v
    i=s[a]
    z=dict(v)
    for j,t in enumerate(s):
        if t==16 or t==i: continue
        if i<t and a%4>j%4:
            d=int(a//4<=j//4<b//4)-int(b//4<=j//4<a//4)
            ij=(i,t)
        elif t<i and j%4>a%4:
            d=int(a//4>=j//4>b//4)-int(b//4>=j//4>a//4)
            ij=(t,i)
        else:continue
        if d:
            z[ij]=z.get(ij,0)+d
            if not z[ij]:del z[ij]
    return tuple(sorted(z.items()))

def bound(H,r):
    home=bytes(i if i not in H else 16 for i in V)
    table={(home,()):()}
    queue=deque(table)
    stats=Counter()
    while queue:
        key=queue.popleft()
        s,v=key
        w=table[key]
        if len(w)==r: continue
        for b in V:
            if s[b]!=16:continue
            for a in ADJ[b]:
                if s[a]==16:continue
                t=bytearray(s)
                t[a],t[b]=16,s[a]
                u=advance(v,s,a,b)
                check(advance(u,t,b,a)==v,'antisymmetry')
                z=w+((a,b),)
                k=(bytes(t),u)
                stats['moves']+=1
                if k not in table:
                    table[k]=z
                    queue.append(k)
                    continue
                other=table[k]
                # The reference loop is pure and has zero pair windings.
                # Commuting disjoint slides preserves its sign. Remove only
                # immediate inverse pairs exposed by such commutations.
                m=commute_reduce(z+tuple(rev(other)))
                if not m: continue
                stats['nonempty']+=1
                check(not directions(H,m),'reference loop winding')
                if spin_sign(m)<0:
                    raise ValueError(('negative reference loop',H,r,m))
    stats['states']=len(table)
    return stats

def main():
    W=witnesses()
    total=Counter()
    lengths=Counter()
    sizes=Counter()
    for H,w in sorted(W.items()):
        positive(H,w)
        lengths[len(w)]+=1
        orb=isometries(H)
        check(all(len(W[K])==len(w) for K in orb),'invariant cost')
        if H!=min(orb): continue
        sizes[len(w)]+=1
        total.update(bound(H,len(w)//2-1))
    check(dict(lengths)=={8:40,10:144,12:216,14:116,16:40,18:4},'length profile')
    check(sum(sizes.values())==77,'orbits')
    print('Fixed-board lengths',sorted(lengths.items()))
    print('Orbits',sorted(sizes.items()))
    print('Integer crossing lift',sorted(total.items()))
    print('560 direct upper witnesses and all 77 lower certificates PASS')

if __name__=='__main__':main()
