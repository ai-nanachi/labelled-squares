"""Check the displayed T subscripts, not merely the underlying word IDs."""
from itertools import combinations
from pathlib import Path
from re import findall, fullmatch
from geometry import check
from coordinates import identify
from verify9 import read,grid,trace

ROOT=Path(__file__).resolve().parents[1]
PATH=(0,1,2,3,7,6,5,4,8,9,10,11,15,14,13,12)
def descent(s,i):
    check(s>>i&1 and not s>>(i+4)&1,'vacancy')
    t=s^(17<<i)
    return (sum(s>>k&1 for k in PATH[:PATH.index(i)+1]),
            sum(t>>k&1 for k in PATH[:PATH.index(i+4)+1]))
def arm(s,i,j):
    return tuple(pair for pair in (descent(s,i),descent(s^(17<<i),j)) if pair[0]!=pair[1])
def read_rank(s):
    m=fullmatch(r'T_\{(\d+),(\d+)\}',s)
    check(m,'rank pair syntax')
    return tuple(map(int,m.groups()))
def small_table(t):
    line,letters=findall(r'(?m)^ pq&([&0-9]+)\\\\ \\hline\n T_\{pq\}&([^\n]+)',t)[0]
    A=[tuple(map(int,p)) for p in line.split('&')]
    B=letters.replace(r'\ell','l').split('&')
    check(B==list('abchijklmnop'),'names in upper strip')
    check(A==[(1,2),(2,3),(3,4),(1,3),(1,4),(1,5),(1,6),(1,7),(2,4),(2,5),(2,6),(3,5)],
          'rank table for eight tiles')
    return dict(zip(B,A))
def top(x,table):
    if x.startswith('T_'):return read_rank(x)
    slot=x[2];a,b=table[slot]
    if x=='x_'+slot:return a,b
    if x=='u_'+slot:return 4+a,4+b
    check(x=='v_'+slot+'^{-1}','bottom strip means the inverse')
    return 13-b,13-a
def bridge12(tex):
    D=small_table(tex)
    R=findall(r'(?m)^(\d+) *& *(\d+),(\d+) *& *([^\n]+)',tex)
    check(len(R)==3,'missing bridge')
    for u,i,j,u0 in R:
        s,i,j=map(int,(u,i,j))
        a,b=u0.rstrip('\\').split('=')
        got=tuple(tuple(top(x,D) for x in word.split()) for word in (a,b))
        check(s.bit_count()==12 and got==(arm(s,i,j),arm(s,j,i)),('printed twelve-tile equation',s,got))

def bridge13(t):
    d=t.split(r'\label{full}',1)[1].split(r'\sub{The remaining commutations}',1)[0]
    lines=findall(r'(T_\{\d+,\d+\})(T_\{\d+,\d+\})=(T_\{\d+,\d+\})(T_\{\d+,\d+\})\.',d)
    check(len(lines)==1,'missing equation')
    s,i,j=map(int,findall(r'mask \$(\d+)\$ and downward sources \$(\d+),(\d+)\$',d)[0])
    name13,_,at=identify(13)
    q=frozenset(a for a in range(16) if s>>a&1)
    nums=(at(q,i),at(q-{i}|{i+4},j),at(q,j),at(q-{j}|{j+4},i))
    printed=tuple(map(read_rank,lines[0]))
    expected=arm(s,i,j)+arm(s,j,i)
    check(tuple(a for a in range(16) if a not in q)==(6,11,15),'vacant sites')
    check(nums==(11,15,19,10),'numerical generators')
    check(printed==expected==tuple(name13[k][1:] for k in nums),('printed thirteen-tile equation',printed,expected))
    check('The vacancies are $6,11,15$.' in d and 'Moving $7$ first sends rank $5$ to rank $10$' in d,
          'bridge prose')
    check(r'$z=[s_6,s_8]$' in d and r'$s_6=T_{6,7}$' in d and r'$s_8=T_{7,8}^{-1}T_{7,9}$' in d,
          'common generators')
    check(r'$(T_{6,9}T_{5,9}^{-1})^2$' in d,'common corner')
def nine(t):
    d=t.split(r'\label{nine}',1)[1].split(r'\label{full}',1)[0]
    idx=findall(r'(?m)^ i &([0-9&]+)',d)
    check(len(idx)==2 and [int(i) for r in idx for i in r.split('&')]==list(range(1,23)),'table numbering')
    pw=findall(r'(?m)^ \(p,q\)\\text\{ at gap \}([01]) *&([0-9&]+)',d)
    names=[(int(i),int(a),int(b)) for i,r in pw for a,b in r.split('&')]
    seen=set()
    for a in combinations(PATH[:12],9):
        s=sum(1<<k for k in a)
        for i in a:
            if i>=8 or s>>(i+4)&1:continue
            p,q=descent(s,i)
            if p<q:seen.add((i//4,p,q))
    check(names==sorted(seen) and len(names)==22,'rank table for nine tiles')
    chars=d.split('adjacent transpositions in order,',1)[1].split(r'\]',1)[0]
    corners=[tuple(map(int,w.split(','))) for w in findall(r'\(([-0-9,]+)\)',chars)]
    check(chars.strip().startswith(r'\[') and chars.split(',')[0].split()[-1]=='T','first lift')
    corners.insert(0,tuple(map(int,findall(r'\$T=\(([-0-9,]+)\)\$',d)[0].split(','))))
    roots,P=grid(read())
    check(len(corners)==8 and corners[0]*2==roots[44],'corner lift')
    for i,w in enumerate(corners):
        l=list(range(9));l[i],l[i+1]=l[i+1],l[i]
        check(trace(P,w)==tuple(l),'printed adjacent transposition')
    check(all(5<=names[abs(a)-1][1]<=names[abs(a)-1][2]<=9
              for w in corners[4:] for a in w),'common four')

def main():
    t=(ROOT/'paper'/'squares.tex').read_text('utf8')
    for f in (bridge12,bridge13,nine):f(t)
    print('Both strip tables, eight adjacent lifts, all four displayed bridge equations checked.')
    for a,b,fn in [('T_{5,10}T_{3,4}.','T_{5,9}T_{3,4}.',bridge13),
                   ('x_p T_{4,9}','x_p T_{4,10}',bridge12),
                   ('&24&25&26&34&35','&24&25&27&34&35',nine),
                   ('(-10,11),','(-10,10),',nine)]:
        check(t.count(a)==1,'ambiguous mutation '+a)
        try:fn(t.replace(a,b))
        except ValueError:continue
        raise ValueError('mutation survived '+a)
    print('PASS 4 altered formulae rejected')
if __name__=='__main__':main()
