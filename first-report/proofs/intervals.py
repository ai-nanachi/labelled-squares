"""Independent audit of the three rank identities in Appendix E.

Use lists of actual labels and integer entry counts. The counter avoids
all ranks with zero net charge. This does not use proof term evaluation.
"""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import re
from geometry import check
from coordinates import identify

def simulate(n,steps):
    labels=list(range(n+1))
    cost=Counter()
    for g,p,q in steps:
        check(1<=p<=q<=n,'interval bounds')
        source=labels.pop(p)
        for a in labels[p:q]:
            if g==1:cost[a,source]-=1
            else:cost[source,a]+=1
        labels.insert(q,source)
    return tuple(labels),{k:v for k,v in cost.items() if v}

def identities(a,c):
    g,p,q=a
    h,r,s=c
    if not (1<=p<r and p<=q and r<=s):return
    if q<r:
        yield 'Separated',(a,c,c,a)
    if s<=q:
        yield 'Nested',(a,(h,r-1,s-1),c,a)
    if r<=q<=s and (g==1)!=(h==1):
        yield 'Interleaved',(a,(h,r-1,s),c,(g,p,q-1))

def code(spec):
    by={v:k for k,v in spec.items()}
    return lambda t:0 if t[1]==t[2] else by.get(t)

def match(spec,args):
    index=code(spec)
    for swaps,(a,b,c,d) in enumerate([args,(*args[2:],*args[:2])]):
        if not a:continue
        x=spec[a]
        if c:y=spec[c]
        elif b:y=(spec[b][0],x[2],x[2])
        else:continue
        for name,terms in identities(x,y):
            if tuple(index(t) for t in terms)==(a,b,c,d):
                return name,swaps
    return None

def audit():
    tex=(Path(__file__).resolve().parents[1]/'paper'/'squares.tex').read_text(encoding='utf8')
    totals={}
    for n in [12,13]:
        spec,rows,_=identify(n)
        totals[n]=Counter()
        for row in rows:
            answer=match(spec,row)
            check(answer is not None,('unmatched',row))
            name,swapped=answer
            totals[n][name]+=1
            totals[n]['side swap']+=swapped
            totals[n]['identity letter']+=int(0 in row)
        print(n,dict(totals[n]))
    for name in ['Separated','Nested','Interleaved']:
        a,b=totals[12][name],totals[13][name]
        check(re.search(r'^'+name+r' & '+str(a)+' & '+str(b)+' & '+str(a+b)+r'\\\\',tex,re.M),name)
    # Include degenerate intervals, each orientation and all shared boundaries.
    n=13
    counter=Counter()
    for p,r in combinations(range(1,n+1),2):
        for q,s,g,h in product(range(p,n+1),range(r,n+1),range(3),range(3)):
            for k,t in identities((g,p,q),(h,r,s)):
                check(simulate(n,t[:2])==simulate(n,t[2:]),(k,t))
                counter[k]+=1
    print('Generic parameter samples',dict(counter))
    # The hypothesis on the gap types is necessary for this interleaving.
    a,b,c,d=((0,1,3),(0,1,4),(0,2,4),(0,1,2))
    x=simulate(n,[a,b]);y=simulate(n,[c,d])
    check(x[0]==y[0] and x[1]!=y[1],'equal-sign control failed')
    print('INTERVAL PASS. Sign mutation rejected.')

if __name__=='__main__':audit()
