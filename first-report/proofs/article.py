"""Check printed data against independent enumerations and proof inputs."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import json
import re
from geometry import check
from coordinates import identify, trace
import verify9

ROOT=Path(__file__).resolve().parents[1]


def tables(tex):
    rows=json.loads((ROOT/'proofs'/'squares12.json').read_text('ascii'))
    printed=[]
    for k,w,i,j,rel in re.findall(r"^(\d+) & \\texttt\{([^}]+)\} & \$(\d+),(\d+)\$ & \$(.*?)\$ ",tex,re.M):
        check(int(k)==len(printed)+1,'line number in strip table')
        mask=int(w.replace('\\ ','')[::-1],2)
        rel=rel.replace(' ','').replace(r'\ell','l')
        rel=re.sub(r"([a-z])'",lambda m:m.group(1).upper(),rel)
        printed.append([mask,int(i),int(j),rel])
    check(printed==rows and len(rows)==26,'26 displayed strip moves')
    print('26 printed masks, sources, equations and positions agree with the geometric input')
    D=verify9.read()
    roots,P=verify9.grid(D)
    rec=StringIO()
    with redirect_stdout(rec):
        verify9.clasp(roots,P,D['commutator'])
        verify9.order(D,roots,P)
    C=[int(v) for v in rec.getvalue().split('Transporter:')[1].splitlines()[0].split()]
    printed=tex.split('C={}&(',1)[1].split(').',1)[0]
    check(C==[int(v) for v in re.findall(r'-?\d+',printed)],'transporter word C')
    coeffs=[(j,q) for j,q in D['commutator'] if abs(j)==45]
    for t,(j,q) in zip('PQ',coeffs):
        printed=tex.split('&'+t+'=(',1)[1].split(')',1)[0]
        check(q==[int(v) for v in printed.split(',')],'distinguished path '+t)
    lengths=[len(roots[abs(k)-1])+2*len(t) for k,t in D['commutator']]
    check(str(sum(lengths))+' signed letters' in tex,'free length')
    printed=[list(map(int,s.split('&'))) for s in re.findall(r'^(\d+(?:&\d+){5})\\\\',tex,re.M)]
    check(len(printed)==9,'number of levels')
    actual=[list(map(int,s.split())) for s in rec.getvalue().splitlines() if re.fullmatch(r'(?:\s+\d+){5}',s)]
    check(len(actual)==9,'number of printed replay results')
    for pr,r,level in zip(printed,actual,D['levels']):
        k,g,a,b,c= r
        check(pr==[k,g,len(level['in']),len(level['proof']),b,c],'index counts')
        check(a==pr[2]+pr[3],'row total')
    print('Nine-tile C, P, Q, free cancellation length and every entry of the index table agree')


def board_tables(tex):
    spec,rows,at=identify(12)
    blocks=tex.split('Each of $j,m,c,p$')[1]
    v=[(int(a),int(b)) for a,b in re.findall(r'\((\d+),(\d+)\)',blocks.split('The sixteen resulting')[0])]
    check(len(v)==8,'upper and lower mask examples')
    expected1=[(0,1,5),(0,2,4),(0,3,4),(0,3,5)]
    expected2=[(2,8,12),(2,9,11),(2,9,10),(2,8,10)]
    for k,(m,i) in enumerate(v[:4]):
        for l,(p,j) in enumerate(v[4:]):
            B=frozenset(t for t in range(16) if (m+256*p)>>t&1)
            a,b=at(B,i),at(B,j)
            check(spec[a]==expected1[k] and spec[b]==expected2[l],'letters in end intervals')
            check((a,b,b,a) in rows,'printed end commutation')
    found=[tuple(map(int,q)) for q in re.findall(r'^(\d+) *& *(\d+),(\d+) *&',tex,re.M)]
    check(len(found)==3,'bridges')
    interior=[(52,313,329,0),(53,329,345,52),(330,666,0,329)]
    def square(m,i,j,num):
        B=frozenset(t for t in range(16) if m>>t&1)
        return (num(B,i),num(B-{i}|{i+4},j),num(B,j),num(B-{j}|{j+4},i))
    for args,t in zip(found,interior):
        r=square(*args,at)
        check(r==t,'bridge '+str((r,t)))
    spec,rows,at=identify(13)
    found=re.findall(r'mask \$(\d+)\$ and downward sources \$(\d+),(\d+)\$',tex)
    check(len(found)==1 and square(*map(int,found[0]),at)==(11,15,19,10),'thirteen-tile bridge')
    w=(8,-3,-22,21,3,-8,-21,22)
    check('$(8,-3)$ and $(-22,21)$' in tex,'rank words in Appendix C')
    check(not trace(13,spec,w)[1],'zero charge')
    print('16 end commutations, 4 bridges and the rank-word convention checked')


def run():
    tex=(ROOT/'paper'/'squares.tex').read_text('utf-8')
    tables(tex)
    board_tables(tex)
    print('ARTICLE DATA PASS')


if __name__=='__main__':
    run()
