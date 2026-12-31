"""Independent geometric audits. Only the Python standard library is used.

No Lean, no group-presentation search. Reproduce the normalisation by
actual slide squares and faces, check the strip inclusions and the three
classes of spectator permutations, and compute the sign in integers.
"""
from itertools import combinations, product
from collections import deque
from math import comb
from pathlib import Path
import json


def check(v, message):
    if not v:
        raise ValueError(message)


def rev(w):
    return [(b,a) for a,b in reversed(w)]


def slide(B,a,b):
    check(a in B and b not in B,'edge endpoints')
    return B - {a} | {b}


def word(B, w, width=4):
    p = {i:i for i in B}
    for a,b in w:
        check(abs(a%width-b%width)+abs(a//width-b//width)==1,'unit edge')
        check(a in p and b not in p,'edge occupied')
        p[b] = p.pop(a)
    return p


def canon(x):
    out = []
    for i in x:
        if not i:
            continue
        if out and out[-1]==-i:
            out.pop()
        else:
            out.append(i)
    while out and out[0]==-out[-1]:
        out=out[1:-1]
    if not out:
        return ()
    return min(tuple(a[i:]+a[:i]) for a in (out,[-t for t in out[::-1]]) for i in range(len(out)))


def read_mask(m):
    return frozenset(i for i in range(16) if m>>i & 1)


def board(h,n):
    N = 4*h
    snake = [i if i//4%2==0 else i^3 for i in range(N)]
    edges = list(zip(snake,snake[1:]))
    verts = [frozenset(b) for b in combinations(range(N),n)]
    def ordered(B):
        return [j for j in snake if j in B]
    def code(B,a):
        C = slide(B,a,a+4)
        p = ordered(B).index(a)+1
        q = ordered(C).index(a+4)+1
        check(p<=q,'downward gap')
        return (a//4,p,q) if p!=q else None
    D = {(B,a):code(B,a) for B in verts for a in range(N-4) if a in B and a+4 not in B}
    # Compare every vertical edge by sliding disjoint spectators by one
    # snake position, or by sliding the moving tile across a vacant face.
    ids={v:i for i,v in enumerate(D)}
    y=len(ids)
    parent = list(range(y+1))
    def root(k):
        while parent[k]!=k:
            parent[k]=parent[parent[k]]
            k=parent[k]
        return k
    def unite(a,b):
        parent[root(a)]=root(b)
    for (B,a),k in ids.items():
        if (a,a+4) in edges:
            unite(k,y)
        for i,j in edges:
            if i in (a,a+4) or j in (a,a+4):
                continue
            if i in B and j not in B:
                unite(k,ids[slide(B,i,j),a])
        if a%4!=3 and a+1 not in B and a+5 not in B:
            unite(k,ids[slide(B,a,a+1),a+1])
    known={None:root(y)}
    for e,t in D.items():
        check(known.setdefault(t,root(ids[e]))==root(ids[e]),'rank equivalence')
    check(len(set(known.values()))==len(known),'rank distinctions')
    r=N-n
    bounds={(g,p,q) for g in range(h-1) for p,q in combinations(range(1,n+1),2)
            if q-p<=6 and 8*g+10-2*r<=p+q<=8*g+8}
    check(set(known)-{None}==bounds,'capacity list')
    triples=sorted(bounds)
    num={a:i for i,a in enumerate(triples,1)}
    num[None]=0
    def square(B,i,j):
        check(len({i,i+4,j,j+4})==4,'disjoint')
        return tuple(num[k]*e for k,e in [
            (D[B,i],1),(D[slide(B,i,i+4),j],1),
            (D[slide(B,j,j+4),i],-1),(D[B,j],-1)] if k)
    all_sq=[(B,i,j) for B in verts for i,j in combinations(range(N-4),2)
            if (B,i) in D and (B,j) in D]
    S={canon(square(B,i,j)) for B,i,j in all_sq}-{()}
    check((len(verts),len(D),len(triples),len(all_sq),len(S))==
          {(3,8):(495,960,24,672,65),(3,9):(220,360,22,192,43),
           (4,12):(1820,4368,45,3828,234),(4,13):(560,1092,37,696,123)}[h,n],'board census')
    print('Board',4,h,n,'states, verticals, nonidentity tags, squares, cyclic classes:',
          len(verts),len(D),len(triples),len(all_sq),len(S))
    return D,triples,square,all_sq


def overlap(small,big,n):
    # Every strip square in each orientation survives the embedding.
    # There is no need to assume injectivity of either strip group.
    U,us,uSquare,ss=small
    D,ls,large,ll=big
    extra=frozenset(range(12,16))
    opposite=frozenset(range(4))
    for (B,i),d in U.items():
        R=frozenset((j^3)+4 for j in B)|opposite
        check(D[B|extra,i]==d,'top orientation')
        check(D[R,(i^3)+4]==((d[0]+1,d[1]+4,d[2]+4) if d else None),'bottom orientation')
    for B,i,j in ss:
        large(B|extra,i,j)
        large(frozenset((k^3)+4 for k in B)|opposite,(i^3)+4,(j^3)+4)
    extra_tags=set(ls)-set(us)-{(g+1,p+4,q+4) for g,p,q in us}
    expected={(1,4,10)}
    if n==12:
        expected|={(1,3,9),(1,4,9)}
    check(extra_tags==expected,'missing tags')
    scenarios = {12:[(30647,2,7,(11,16,-20)),(29631,2,7,(12,20,-11,-25)),
                     (14327,7,10,(21,40,-20))],
                 13:[(30655,2,7,(11,15,-10,-19))]}
    for m,i,j,r in scenarios[n]:
        check(large(read_mask(m),i,j)==r,'bridge')
    if n==12:
        for (a,i,c),(b,j,d) in product([(222,1,4),(189,2,8),(63,2,11),(159,2,12)],
                                         [(207,9,39),(159,10,41),(63,10,40),(189,10,37)]):
            check(large(read_mask(a+b*256),i,j)==(c,d,-c,-d),'remote commutation')
    print(n,'tiles, both embeddings and every extra tag certified')


def test_squares():
    d8=board(3,8)
    d9=board(3,9)
    d12=board(4,12)
    d13=board(4,13)
    overlap(d8,d12,12)
    overlap(d9,d13,13)
    # Printed movement table, checked directly against normalised letters.
    letter_pairs = [(1,2),(2,3),(3,4),(1,3),(1,4),(1,5),(1,6),(1,7),
                    (2,4),(2,5),(2,6),(3,5)]
    names='abchijklmnop'
    _,upper,diamond,_=d8
    trans={}
    for k,(g,p,q) in enumerate(upper,1):
        trans[k]=ord(names[letter_pairs.index((p,q))]) if not g else -ord(
            names[letter_pairs.index((9-q,9-p))].upper())
    cases=json.loads((Path(__file__).parent/'squares12.json').read_text('ascii'))
    check(len(cases)==26,'printed square count')
    for m,i,j,s in cases:
        a,b=s.split('=')
        def rel(a,b): return [ord(x) for x in a]+[-ord(x) for x in b[::-1]]
        def read(w): return [trans.get(t,-trans.get(-t,0)) for t in w]
        check(canon(rel(a,b))==canon(read(diamond(read_mask(m),i,j))),'display '+s)
        d=read_mask(m)
        d=slide(slide(d,i,i+4),j,j+4)
        k=frozenset(11-x for x in d)
        check(canon(rel(a.swapcase(),b.swapcase()))==canon(read(diamond(k,7-i,7-j))),
              'rotated '+s)
    print('26 squares, their half-turns and both copies checked')
    return d9


def mobility(sites,holes,kind):
    # Generate the necessary complementary groups from actual closed motions.
    sites=frozenset(sites)
    occ=sites-set(holes)
    labels=sorted(occ)
    todo=deque([occ])
    placements={occ:tuple(labels)}
    gs=set()
    while todo:
        s=todo.popleft()
        p=dict(zip(sorted(s),placements[s]))
        for i,j in product(s,sites-s):
            if abs(i%4-j%4)+abs(i//4-j//4)!=1:
                continue
            t=slide(s,i,j)
            q=p.copy(); q[j]=q.pop(i)
            new=tuple(q[h] for h in sorted(t))
            if t not in placements:
                placements[t]=new
                todo.append(t)
            else:
                back=dict(zip(placements[t],new))
                gs.add(tuple(back[h] for h in labels))
    k=3 if kind=='A' else 2
    parts={tuple(a for a,b in zip(labels,g) if a!=b) for g in gs}
    parts={v for v in parts if len(v)==k}
    todo=list(parts)
    while todo:
        P=todo.pop()
        for g in gs:
            tmp=tuple(sorted(g[labels.index(j)] for j in P))
            if tmp not in parts:
                parts.add(tmp)
                todo.append(tmp)
    check(len(parts)==comb(len(occ),k),'spectator group')
    print('Contains',kind+str(len(occ)), 'on',sorted(sites), 'supports',len(parts))


def lift(w):
    # Unnormalised integral Clifford product. Mask i represents the
    # increasing product of generators given by its nonzero bits.
    def left(i,m):
        return m^(1<<i),(-1)**((m% (1<<i)).bit_count())
    P={0:1}
    for a,b in w:
        sign=-1 if abs(a-b)==4 and a%2 else 1
        Q={}
        for m,t in P.items():
            Q[m]=Q.get(m,0)+sign*t
            k,i=left(a,m); l,j=left(b,k)
            Q[l]=Q.get(l,0)+sign*t*i*j
        P={m:v for m,v in Q.items() if v}
    return P


def spin():
    edges=[(i,j) for i,j in combinations(range(16),2) if abs(i%4-j%4)+abs(i//4-j//4)==1]
    check(len(edges)==24,'adjacency')
    ds=0
    for a,b in edges:
        check(lift([(a,b),(b,a)])=={0:2},'reverse')
        for c,d in edges:
            if len({a,b,c,d})==4:
                ds+=1
                check(lift([(a,b),(c,d)])==lift([(c,d),(a,b)]),'disjoint')
    check(ds==448,'pair census')
    for i in (0,1,2,4,5,6,8,9,10):
        U=[i,i+1,i+5,i+4]
        for a,b,c,d in (Q[k:]+Q[:k] for Q in [U,U[::-1]] for k in range(4)):
            S=[(a,b),(b,c),(c,d),(d,a)]
            T=[(b,c),(a,b),(c,d),(d,a)]
            check(lift(S*3)=={0:64},'face')
            check(lift(T*2)=={0:-16},'exchange')
    A=[(1,5),(0,1),(5,4),(4,0)]
    B=[(10,6),(9,10),(6,5),(5,9)]
    loop=A+B+rev(A)+rev(B)
    s=set(range(16))-{4,5,6}
    check(word(s,loop)=={i:i for i in s},'labelled end')
    p=word({4,5,6},[(b,a) for a,b in loop])
    check(p=={4:6,5:4,6:5},'hole cycle')
    check(lift(loop*3)=={0:-(2**24)},'negative cube')
    print('24 inverses, 224 disjoint pairs, 72 face and exchange readings,',
          '16 moves and cube -2^24 before normalisation')


if __name__=='__main__':
    test_squares()
    mobility(range(8),[4,5],'S')
    mobility(range(4,12),[4,5,11],'S')
    mobility(range(8,16),[11],'A')
    mobility(set(range(16))-{0,1,4,5},[6],'A')
    spin()
    print('GEOMETRY PASS')
