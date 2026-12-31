"""Independent replay of the two circuits, 78 winding columns and contraction.

Every check uses integer arithmetic. The column test counts crossings on
the positive real ray, with exactly one endpoint of a vertical step included.
"""
from itertools import combinations,permutations
from pathlib import Path
import re

START=tuple(i for i in range(16) if i not in (4,5,6))
PAIRS=tuple(combinations(START,2))
A=[(1,5),(0,1),(5,4),(4,0)]
B=[(10,6),(9,10),(6,5),(5,9)]
def check(cond,why):
    if not cond: raise ValueError(why)
def inv(w):return [(v,u) for u,v in reversed(w)]
def xy(i):return i%4,i//4
def marker(i):return (i%4,2*(i//4)+(i==1)-(i==10))
def frames(w):
    cur={i:i for i in START}
    yield cur.copy()
    for u,v in w:
        check(u in cur.values() and v not in cur.values(),'occupancy')
        check(0<=v<16 and abs(u%4-v%4)+abs(u//4-v//4)==1,'unit slide')
        label=next(k for k,i in cur.items() if i==u)
        cur[label]=v
        yield cur.copy()

def crossing(w):
    # Work in one fixed orientation per pair. Reversing roles for a
    # single slide could create a false crossing at a moving label.
    s=frames(w)
    first=p=next(s)
    counts=dict.fromkeys(PAIRS,0)
    for q in s:
        k=next(i for i in START if p[i]!=q[i])
        for j in START:
            if k==j:continue
            a,b=sorted((k,j))
            x=p[b]%4-p[a]%4
            y=p[b]//4-p[a]//4
            u=q[b]%4-q[a]%4
            v=q[b]//4-q[a]//4
            if x==u and x>0:
                counts[a,b]+=int(y<=0<v)-int(v<=0<y)
        p=q
    check(first==p,'labelled endpoint')
    return counts

def compatible(m,path):
    positions=list(frames(path))
    check(len(positions)==17 and positions[0]==positions[-1],'length and endpoints')
    for i,j in PAIRS:
        # Affine interpolation between consecutive endpoints preserves
        # the weak order for the entire time interval of the slide.
        check(any(m(a)[d]<m(b)[d] and
                 all(xy(p[a])[d]<=xy(p[b])[d] for p in positions)
                 for a,b in ((i,j),(j,i)) for d in (0,1)),('marker order',i,j))

def test(tex):
    page=tex.split(r'\sub{Two circuits suffice',1)[1].split(r'\newsec{',1)[0]
    tour,orbit=[list(map(int,re.findall(r'\d+',v))) for v in
                re.findall(r'\\\[(.*?)\\\]',page,flags=re.S)[:2]]
    check(len(tour)==15 and tour[0]==tour[-1]==4,'vacancy circuit')
    C=list(zip(tour[1:],tour))
    p=list(frames(C))[-1]
    q=list(frames(C+A))[-1]
    check(sorted(orbit)==list(START) and all(p[i]==j for i,j in
        zip(orbit,orbit[1:]+orbit[:1])),'13-cycle')
    smaller=[i for i in orbit if i!=0]
    check(q[0]==0 and all(q[i]==j for i,j in
        zip(smaller,smaller[1:]+smaller[:1])),'12-cycle')
    # Use signed powers for shorter approaches.
    def put(wh,site,word):
        for t in range(7):
            for step in [word,inv(word)]:
                if list(frames(step*t))[-1][wh]==site:return step*t
        raise ValueError('orbit')
    largest=0
    for i,j in permutations(START,2):
        a=put(i,0,C)
        t=list(frames(a))[-1][j]
        a+=put(t,1,C+A)
        r=list(frames(a))[-1]
        check((r[i],r[j])==(0,1),'approach')
        check(len(a)<=192,'length bound')
        if i<j:
            w=a+A+A+inv(a)
            largest=max(largest,len(w))
            h=crossing(w)
            check(h[i,j]==1 and all(v==0 for k,v in h.items() if k!=(i,j)),('column',i,j))
    loop=A+B+inv(A)+inv(B)
    compatible(marker,loop)
    check(not any(crossing(loop).values()),'windings')
    print('Tour, 156 ordered placements and 78 basis columns OK. Maximum slides',largest)
    print('Contraction certificate OK for 78 pairs at all 17 vertices')
    # Two independent corruptions must be rejected.
    for f in [lambda:compatible(xy,loop),lambda:list(frames(C[:-1]+[(5,0)]))]:
        try:f()
        except ValueError:continue
        raise AssertionError('damaged proof passed')
    print('Marker and slide mutations rejected')
if __name__=='__main__':
    test((Path(__file__).resolve().parents[1]/'paper'/'squares.tex').read_text('utf-8'))
