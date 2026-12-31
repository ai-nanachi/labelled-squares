"""Signed Coxeter certificate, Python 3.10+, standard library.

The verifier uses the 43 genuine square words and the two corner squares
but no Schreier stages, no Lean tables, no stored orientation keys, and
no permutations as a test of equality in the unknown group.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
from math import factorial
import re
from verify9 import read,grid,inv,trim,norm,turn,known,require

HERE=Path(__file__).resolve().parent

def parse(word):
    require(word.isascii() and word and all('a'<=t.lower()<='v' for t in word),'letter range')
    return tuple((1 if c.islower() else -1)*(ord(c.lower())-96) for c in word)

def orientations(w):
    return {turn(w,i) for i in range(2*len(w))}

def follows(x,y,w):
    # At a cyclically reduced seam the cancelled letters may all be
    # rotated to a common initial segment. Even a zero overlap is sound.
    k,r=divmod(len(x)+len(y)-len(w),2)
    if r or k<0 or k>min(len(x),len(y)):return False
    A=orientations(x)
    B=orientations(y)
    for a in A:
        for b in B:
            if a[:k]==b[:k] and norm(inv(a[k:])+b[k:])==w:
                return True
    return False

def verify_rows(roots,lines):
    rows=list(map(norm,roots))
    require(len(rows)==45 and len(set(rows))==45,'source rows')
    seen=set(rows)
    for line in lines:
        j,name,u,v=line.split()
        require(int(j)==len(rows)+1,'row number')
        w=norm(parse(name))
        require(w and w not in seen,'duplicate or empty relation '+j)
        x=known(int(u),rows)
        y=known(int(v),rows)
        require(follows(x,y,w),'failed splice '+j)
        rows.append(w)
        seen.add(w)
    return seen

def conclusions(seen,tex=None):
    data={}
    if tex is not None:
        body=tex.split(r'\sub{The signed adjacent exchanges}',1)[1].split(
           r'\sub{How to check the identities}',1)[0]
        require(r'\zeta=e_7^3' in body,'printed sign word')
        require(r'\zeta^{[i\in\{3,4,5,7\}]}' in body,'printed adjacent exponents')
        require(r'\zeta^{[i\in\{1,2,3,7,14,16,17,19\}]}' in body,'printed generator signs')
        require(r's_i s_j s_i&=s_j\zeta' in body and r'i+1<j' in body,'printed distant sign')
        for i,side in re.findall(r'\\widehat e_([\d{}]+)&([es_\d{}]+)',body):
            k=int(i.strip('{}'))
            require(k not in data,'duplicate printed generator')
            data[k]=re.findall(r'([es])_\{?(\d+)\}?',side)
        require(len(data)==18,'generation table')
    z=(7,7,7)
    t=[(),(8,-3),(6,),(10,),(-10,11),(15,-18),(18,),(21,),(-21,22)]
    count=Counter()
    def check(x,y,kind):
        rel=norm(x+inv(y))
        require(not rel or rel in seen,('unproved',kind,x,y))
        count[kind]+=1
    check(z+z,(),'sign')
    for i in range(1,9):check(t[i]*2,(),'involution')
    for i,j in combinations(range(1,9),2):
        a,b=t[i],t[j]
        if j==i+1:
            k=int(i in (3,4,5,7))
            check(a+b+a+k*z,b+a+b,'adjacent')
        else:
            check(a+b+a,b+z,'distant')
    # Every right side is a product of signed lifts and previously
    # accounted-for letters. In each row the left side is e_i z^delta.
    made={6,10,18,21}
    require({t[i][0] for i in range(1,9) if len(t[i])==1}==made,'singletons')
    def get(i):
        require(i in made,'later generator')
        return (i,)
    def make(i,x):
        require(i not in made,'letter used twice')
        check((i,)+int(i in (1,2,3,7,14,16,17,19))*z,x,'generation')
        if tex is not None:
            rhs=tuple(letter for op,index in data[i] for letter in
                      (t[int(index)] if op=='s' else get(int(index))))
            require(x==rhs,('printed expression',i))
        made.add(i)
    make(1,t[1]+get(6))
    for i in range(2,6):make(i,get(i-1)+t[i+1])
    make(7,t[2]+t[3])
    make(8,get(7)+t[4])
    make(9,get(8)+t[5])
    make(11,get(10)+t[4])
    make(15,t[5]+get(18))
    make(16,get(15)+t[7])
    make(13,t[4]+get(16))
    make(14,get(13)+t[8])
    make(12,t[3]+get(14))
    make(17,get(16)+t[8])
    make(19,get(18)+t[7])
    make(20,get(19)+t[8])
    make(22,get(21)+t[8])
    require(made==set(range(1,23)),'generation incomplete')
    return count

def run():
    roots,_=grid(read())
    lines=(HERE/'splices.txt').read_text('ascii').splitlines()
    seen=verify_rows(roots,lines)
    tex=(HERE.parent/'paper'/'squares.tex').read_text('utf8')
    counts=conclusions(seen,tex)
    require(str(len(lines))+' new rows' in tex,'printed join count')
    require(str(len(seen))+' rows' in tex,'printed equation count')
    print('Signed lifts',dict(counts))
    print('Splices',len(lines),'distinct equations',len(seen),'largest word',max(map(len,seen)))
    print('Signed Coxeter bound',2*factorial(9))
    # Reject an unavailable parent, an unrelated equation and removal of
    # a required conclusion. A change of orientation alone is harmless.
    wrong=lines.copy()
    row=wrong[0].split()
    row[2]=row[0]
    wrong[0]=' '.join(row)
    altered=lines.copy()
    altered[0]=altered[0].replace(altered[0].split()[1],'aa')
    tests=[lambda:verify_rows(roots,wrong),lambda:verify_rows(roots,altered),
           lambda:conclusions(seen-{norm((7,)*6)})]
    for f in tests:
        try:f()
        except ValueError:continue
        raise AssertionError('false certificate accepted')
    print('Three corruptions rejected')
if __name__=='__main__':run()
