"""An independent fixed-start lower-bound test. Python 3.10+, no project imports.

Explore all 560 rooted boards, with no use of rotations or reflections to
reduce the search. Store only total winding parity for an open path.
Use a vertical ray, degree modulo two and a Clifford row over F_3.
"""
from itertools import combinations
from collections import Counter

def need(h,info):
    if not h:raise ValueError(info)

def distance(H):
    # Closed formula for the predicted half length. In row-major order
    # the first correction is a corner and its two neighbours. The second
    # correction consists of the two 8-element exceptional orbits.
    def d(i,j):
        return abs(i//4-j//4)+abs(i%4-j%4)
    def cost(c):
        return sum(max(0,d(i,c)-1) for i in H)
    corners=[i for i in H if i in (0,3,12,15)]
    c0=(len(corners)==1 and sum(d(corners[0],i) for i in H)==2)
    c1=(len(corners)==2 and d(*corners)==3 and
        sum(d(i,j) for i,j in combinations(H,2)) in (6,8))
    # For the cost-3 exceptions the third site lies on the side joining
    # the two corners, or is interior and one unit from this side.
    if c1:
        extra=next(i for i in H if i not in corners)
        c1=(sum(d(extra,c) for c in corners)==3 or extra in (5,6,9,10))
    return 4+min(map(cost,(5,6,9,10)))+int(c0)-int(c1)

def dual(loop):
    # Pull the scalar functional backwards through the cube of the word.
    f={0:1}
    for i,j in reversed(loop*3):
        aa,bb=1<<i,1<<j
        sign=-1 if (i>j)^((i%4==j%4) and (i%2==1)) else 1
        g={}
        for k,r in f.items():
            u=r*sign
            p=k^bb
            t=p^aa
            s=(k&(bb-1)).bit_count()+(p&(aa-1)).bit_count()
            g[k]=g.get(k,0)+u
            g[t]=g.get(t,0)+(-u if s%2 else u)
        f={k:r%3 for k,r in g.items() if r%3}
    need(f in ({0:1},{0:2}),('non-central cube',loop,f))
    return f[0]

def toggle(s,i,j):
    # Differences use the smaller initial label first. At a horizontal
    # slide one counts crossings of the positive vertical ray modulo 2.
    if abs(i-j)==4:return 0
    k=s[i]
    a,b=sorted((i%4,j%4))
    row=i-i%4
    total=0
    for h in range(a,row,4):
        if s[h]>k:total^=1
    for h in range(row+4+b,16,4):
        if 0<s[h]<k:total^=1
    return total

def walk(H,r):
    stats=Counter()
    # The entry at a site is zero for a vacancy, 1+initial index otherwise.
    initial=tuple(i+1 if i not in H else 0 for i in range(16))
    older=set()
    layer={(initial,0):((),(0,)*16)}
    for level in range(r):
        next_layer={}
        for (s,q),(p,L) in layer.items():
            for i,k in enumerate(s):
                if k==0: continue
                for j in (i-4,i+4,i+1,i-1):
                    if not 0<=j<16 or (abs(i-j)==1 and i//4!=j//4) or s[j]!=0: continue
                    stats['edges']+=1
                    v=list(s)
                    v[j],v[i]=k,0
                    z=q^toggle(s,i,j)
                    key=tuple(v),z
                    if key in older: continue  # the opposite edge was tested earlier
                    # Encode the exact list of local neighbours in base 17.
                    # Occupancy alternates, hence local directions are implicit.
                    M=list(L)
                    M[i],M[j]=17*L[i]+j+1,17*L[j]+i+1
                    a=p+((i,j),)
                    if key not in next_layer:
                        next_layer[key]=a,tuple(M)
                        continue
                    stats['joins']+=1
                    b,t=next_layer[key]
                    if tuple(M)==t:continue
                    loop=a+tuple((y,x) for x,y in reversed(b))
                    need(dual(loop)==1,('shorter loop of even aggregate winding',H,r,loop))
                    stats['cubes']+=1
        stats['states']+=len(layer)
        older=set(layer)
        layer=next_layer
    stats['states']+=len(layer)
    return stats

def main():
    d=Counter()
    stats=Counter()
    for H in combinations(range(16),3):
        s=distance(H)
        need(4<=s<=9,H)
        d[2*s]+=1
        stats.update(walk(H,s-1))
    need(d=={8:40,10:144,12:216,14:116,16:40,18:4},'distribution')
    print('Independent lower bounds',sorted(d.items()))
    print('All 560 balls',sorted(stats.items()))
    print('Even total winding with negative cube, shorter witnesses excluded PASS')
if __name__=='__main__':main()
