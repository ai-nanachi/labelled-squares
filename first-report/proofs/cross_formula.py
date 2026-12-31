"""Check the four-binomial calculation and the winding orientation.

Products use tuples of Clifford indices. Multiplying two monomials
counts the inversions between the tuples, then removes repeated indices.
This is independent of the bit-mask multiplication used in geometry.py.
All values before the common normalizing power of sqrt(2) are integers.
"""
from itertools import permutations
from pathlib import Path
from geometry import check, lift, rev, word

def mul(a,b):
    z={}
    for i,r in a.items():
        for j,s in b.items():
            k=tuple(sorted(set(i)^set(j)))
            sign=(-1)**sum(x>y for x in i for y in j)
            z[k]=z.get(k,0)+sign*r*s
    return {k:a for k,a in z.items() if a}

def add(*parts):
    z={}
    for part in parts:
        for i,r in part.items(): z[i]=z.get(i,0)+r
    return {k:a for k,a in z.items() if a}

def product(*parts):
    z={():1}
    for part in parts:z=mul(z,part)
    return z

def negpair(i,j):
    check(i!=j,'distinct basis elements')
    return mul({(i,):-1},{(j,):1})

def computed(s,k,l,j):
    neg=lambda i,j:add({():1},negpair(i,j))
    return product(neg(s,j),neg(l,s),neg(l,k),neg(k,j))

def formula(s,k,l):
    return mul({():2},add({():1},negpair(l,s),negpair(l,k),negpair(s,k)))

def masks(z,scale):
    return {sum(1<<x for x in i):scale*r for i,r in z.items()}

def winding(i,j,w):
    val=0
    for a,b in w:
        u=b if i==a else i
        v=b if j==a else j
        check(u!=v,'collision')
        val+=(i%4>j%4)*((u//4>v//4)-(i//4>j//4))
        i,j=u,v
    return val

def run():
    paper=(Path(__file__).resolve().parents[1]/'paper/squares.tex').read_text(encoding='utf-8')
    for s in ['(1-e_c e_j)(1-e_l e_c)(1-e_l e_k)(1-e_k e_j)',
              '2(1-e_l e_c-e_l e_k-e_c e_k)',r'$-1$ in the drawing']:
        check(s in paper,'cross calculation or orientation text')
    corner=[(2,6),(3,2),(6,7),(7,3)]
    opposite=[(1,5),(0,1),(5,4),(4,0)]
    check(winding(2,3,corner*2)==-1 and winding(0,1,opposite*2)==1,'calibration')
    counts={-1:0,0:0,1:0}
    for c in [5,6,9,10]:
        for i,j,k,l in permutations([c-1,c+1,c-4,c+4]):
            a=[(i,c),(c,k)]
            b=[(j,c),(c,l)]
            w=a+b+rev(a)+rev(b)
            p=set(range(16))-{c,k,l}
            check(word(p,w)=={x:x for x in p},'every label returns')
            r=computed(c,k,l,j)
            check(r==formula(c,k,l),'binomial expansion')
            check(masks(r,4)==lift(w),'normalized slide product')
            check(product(r,r,r)=={():-64},'negative cube')
            t=winding(i,j,w)
            counts[t]+=1
            check((t!=0)==(i+k==2*c),'opposite arms')
            check(all(winding(i,z,w)==winding(j,z,w)==0 for z in p-{i,j}),'spectators')
    check(counts=={-1:16,0:64,1:16},'winding distribution')
    print('96 ordered choices of four arms. All lift cubes are negative.')
    print('Moving pair winding -1, 0, +1 on',counts[-1],counts[0],counts[1],'choices.')
    print('The two corner exchanges have opposite winding calibrations.')

if __name__=='__main__':run()
