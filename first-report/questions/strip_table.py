"""Read the twenty-six displayed squares and check each pointer to StripCore.

Python 3.10+, standard library. The four embeddings are read from site
numbers and occupancies. The rank codes are computed by counting occupied
sites along the snake, without using the Lean implementation of cut.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
HERE = ROOT / "questions"
SNAKE = [4*r + (c if r % 2 == 0 else 3-c) for r in range(4) for c in range(4)]
INDEX = {s: k for k, s in enumerate(SNAKE)}

def check(ok, note):
    if not ok:
        raise ValueError(note)

def mask(sites):
    return sum(1 << i for i in sites)

def bitset(number):
    return {x for x in range(16) if (number >> x) & 1}

def ranks(board, i):
    check(i in board and i+4 not in board and 0 <= i < 12, "illegal slide")
    after = (board - {i}) | {i+4}
    p = 1 + sum(INDEX[z] < INDEX[i] for z in board)
    q = 1 + sum(INDEX[z] < INDEX[i+4] for z in after)
    return (p, q), after

def grid(board, i, j):
    check(len({i, j, i+4, j+4}) == 4, "shared endpoint")
    a, one = ranks(board, i)
    b, end = ranks(one, j)
    c, two = ranks(board, j)
    d, other = ranks(two, i)
    check(end == other, "different terminal boards")
    def code(k, pq):
        p, q = pq
        return 0 if p == q else 256*(k//4) + 16*p + q
    return [mask(board),i,j,code(i,a),code(j,b),code(j,c),code(i,d)], [a,b,c,d]

def embed(holes, i, j, turn, lower):
    # A half-turn reverses a descent. Start with the opposite corner
    # of the commuting square to write both moves as descents again.
    full = set(range(12)) - holes
    if turn:
        full = {11-x for x in (full - {i,j}) | {i+4,j+4}}
        i, j = 7-i, 7-j
    if lower:
        def move(x):
            return 4*(x//4+1) + 3-x%4
        return {move(x) for x in full} | set(range(4)), move(i), move(j)
    return full | set(range(12,16)), i, j

def inverse(w):
    return [(k,-e) for (k,e) in reversed(w)]

def orbit(w):
    # Cyclic change of base point and reversal give equivalent relators.
    return {tuple(u[n:]+u[:n]) for u in (w,inverse(w)) for n in range(len(u))}

def compare_equation(moves, pairs, table, relation):
    product = []
    for i,(p,q) in zip(moves,pairs):
        if p == q:
            product.append([])
        elif i < 4:
            product.append([(table[p,q],1)])
        else:
            product.append([(table[9-q,9-p].upper(),-1)])
    a, b, c, d = product
    x, y = relation.split("=")
    written = [(letter,1) for letter in x] + inverse([(letter,1) for letter in y])
    check(tuple(written) in orbit(a+b+inverse(c+d)), ("relation",relation))
    return [next((k if e==1 else '-' + k for k,e in item), '1') for item in product]

def extract():
    src=(ROOT/"src/StripCore.lean").read_text("utf8").splitlines()
    paper=(ROOT/"paper/squares.tex").read_text("utf8")
    letters, names = re.findall(r'(?m)^ pq&([&0-9]+)\\\\ \\hline\n T_\{pq\}&([^\n]+)',paper)[0]
    named = names.replace(r"\ell","l").split("&")
    table = {tuple(map(int,s)):key for s,key in zip(letters.split("&"),named)}
    check(len(table) == len(set(named)) == 12, "rank table")
    raw = json.loads((ROOT/"proofs/squares12.json").read_text("ascii"))
    main = []
    for number, line in enumerate(paper.splitlines(), 1):
        m = re.match(r"^(\d+) & \\texttt\{([^}]+)\} & \$(\d+),(\d+)\$ & \$(.*?)\$ ",line)
        if not m:
            continue
        k, w, first, second, rhs = m.groups()
        check(int(k) == len(main)+1, ("row", k))
        digits = w.replace("\\ ","")
        check(re.fullmatch("[01]{12}",digits) and digits.count("1")==8, ("board",k))
        b = {i for i,d in enumerate(digits) if d=="1"}
        i, j = int(first), int(second)
        label = re.sub(r"([a-z])'",lambda m:m.group(1).upper(),rhs.replace(r"\ell","l").replace(" ",""))
        check(raw[int(k)-1]==[mask(b),i,j,label], ("data",k))
        _, pairs = grid(b,i,j)
        path = compare_equation([i,j,j,i], pairs, table, label)
        main.append(dict(index=int(k),paper=number,digits=digits,a=i,b=j,
                         rel=label,words=path,pairs=pairs,occurrences=[]))
    check(len(main)==len(raw)==26,"display length")
    lean = [(n, list(map(int,found.groups()))) for n,line in enumerate(src,1)
            if (found:=re.search(r"\bh\.sq (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) ",line))]
    check(len(lean)==104+16+3,"number of Lean applications")
    def verify(entry, theorem, expected):
        number, params = entry
        declaration = next(v for v in reversed(src[:number-1]) if v.startswith('theorem '))
        check(declaration.startswith("theorem Flat."+theorem+" "), (number,theorem))
        check(params==expected, (number,params,expected))
        return dict(line=number,args=params)
    for ori in range(4):
        for row in main:
            holes={k for k,x in enumerate(row['digits'])if x=='0'}
            state=embed(holes,row['a'],row['b'],ori%2,ori//2)
            args,pairs=grid(*state)
            out=verify(lean[26*ori+row['index']-1], "di"+str(ori), args)
            row["occurrences"].append(dict(**out,pairs=pairs))
    tags=[(222,1),(189,2),(63,2),(159,2)]
    below=[(207,9),(159,10),(63,10),(189,10)]
    check(all(f"({m},{i})"in paper for m,i in tags+below),"printed end data")
    extras=[]
    for m,i in tags:
        for n,j in below:
            args,_=grid(bitset(m+256*n),i,j)
            entry=lean[104+len(extras)]
            actual=entry[1]
            # Lemma 8 identifies slides by their gap and two ranks.
            # The last four commuting squares use different spectators in Lean.
            recomputed,_=grid(bitset(actual[0]),actual[1],actual[2])
            item=verify(entry,"twoHalves",recomputed)
            check(actual[3:]==args[3:],"end codes")
            check((actual==args)==(m!=159),"end configurations")
            check(len(bitset(actual[0]))==12,"end occupancy")
            extras.append(dict(**item,printed=args))
    bridges=[]
    for m,i,j in [(30647,2,7),(29631,2,7),(14327,7,10)]:
        check(re.search(rf'(?m)^{m}\s*&\s*{i},{j}\s*&',paper),"bridge input")
        args,_=grid(bitset(m),i,j)
        bridges.append(verify(lean[120+len(bridges)],"bridges",args))
    return dict(rows=main,ends=extras,bridges=bridges)

def letter(key):
    if key == '1':
        return '1'
    name=key[-1]
    symbol = 'ℓ' if name.lower() == 'l' else name.lower()
    return symbol + ('′' if name.isupper() else '') + ('⁻¹' if key.startswith('-') else '')

def equation(label):
    return ''.join(letter(c) if c!='=' else ' = ' for c in label)

def links(data):
    def pointer(rec):
        line=rec['line']
        return f'[{line}](../src/StripCore.lean#L{line})'
    text=[
      '# Table 1 in the proof for twelve squares',
      '',
      '[Illustrated version · 日本語 / English](strip.html) · [Table 1](../paper/squares.pdf#page=10) · [Lemma 8](../paper/squares.pdf#page=8) · [Formal source](../src/StripCore.lean)',
      '',
      'Choose one row and read across. Each of the four numbers opens the corresponding application of @Flat.sq@ in @src/StripCore.lean@. Each pair of disjoint slides can be made in either order. After basing these two paths along the snake, their products agree.',
      '',
      'In the upper strip the bottom row stays full. In the lower strip the top row stays full and the strip is reflected left to right. A half-turn reverses a downward slide. The turned versions therefore start at the far corner of the commuting square and reverse both moves.',
      '',
      '表の行から、上側・下側の帯とその半回転で使うLeanの行に移れます。下側の帯は左右反転して移します。半回転では下向きの2手が上向きになるので、元の2手を終えた盤から逆向きに読みます。',
      '',
      '| Row in print | Equation | Upper | Upper, turned | Lower | Lower, turned |',
      '| ---: | :--- | ---: | ---: | ---: | ---: |']
    for row in data['rows']:
        cells=[f"[{row['index']}](../paper/squares.tex#L{row['paper']})",equation(row['rel'])]
        cells.extend(pointer(o) for o in row['occurrences'])
        text.append('| '+' | '.join(cells)+' |')
    text.extend(['','## Reading the numbers','',
      'The command @h.sq m i j a b c d@ checks the equality of two products. The number @m@ is the sum of 2 raised to the occupied site numbers. The slides start at @i@ and @j@, respectively. Their targets are four sites farther down in row order. The product on the left uses codes @a,b@ and the right uses @c,d@. An order-preserving slide gets code zero. Otherwise the code is 256 times the row gap (0, 1, 2) plus 16 times the old rank plus the new rank.',
      '',
      'In row 17 of the upper strip, @h.sq 64359 0 6 21 311 327 20@ gives the two products @j(o′)⁻¹@ and @(n′)⁻¹i@. Multiplying on the left by @n′@ and on the right by @o′@ gives @n′j = io′@.',
      '',
      '## Sixteen commutations at the ends','',
      'The two displayed masks in a row below specify the occupancies in the paper and in @Flat.twoHalves@. Four differ. In each of those four rows both witnesses have been checked separately and give identical gap and rank data. Lemma 8 identifies the based slides.',
      '',
      '下の表の最後の4行で、論文とLeanは動かさない駒の位置が違います。どちらも合法で、2通りの順序で得た順位と段の番号が一致します。補題8により同じ群の関係式を与えます。',
      '',
      '| Paper (m, i, j) | Lean (m, i, j) | Codes in both | Source line |',
      '| --- | --- | --- | ---: |'])
    def nums(items):
        return ' '.join(map(str,items))
    for e in data['ends']:
        text.append(f"| {nums(e['printed'][:3])} | {nums(e['args'][:3])} | {nums(e['args'][3:])} | {pointer(e)} |")
    text.extend(['','## The last three descents','',
      'For the three relations connecting the strips, see @Flat.bridges@ in these lines.',''])
    for e in data['bridges']:
        text.append(f"- {pointer(e)} checks @{nums(e['args'])}@.")
    text.extend(['','## Reproduce','',
      'Run @python -I -B questions/strip_table.py@ in the first-report directory. The script reads the printed TeX rows, recomputes the two paths from occupied sites, identifies the displayed relations up to cyclic permutation and inversion of their relators, and checks the 123 applications against the Lean text. It also compares these links and the interactive input with the recomputed data. The group-theoretic consequences are justified separately in the paper and in Lean.',''])
    return '\n'.join(text).replace('@',chr(96))

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='refresh the two local reading aids')
    args=parser.parse_args()
    data=extract()
    block=json.dumps(data,ensure_ascii=False,separators=(',',':'))
    check('<' not in block,'data block')
    path=HERE/'strip.html'
    s=path.read_text(encoding='utf8')
    a,marker,temp=s.partition('<script type="application/json" id="stripData">')
    old,end,b=temp.partition('</script>')
    check(marker and end,'data slot')
    md=links(data)
    if args.write:
        path.write_bytes((a+marker+block+end+b).encode('utf8'))
        (HERE/'strip.md').write_bytes(md.encode('utf8'))
    else:
        check(old==block,'stale interactive input')
        check((HERE/'strip.md').read_text(encoding='utf8')==md,'stale line references')
    print("PASS 26 printed rows in four orientations, 16 end commutations, 3 bridge relations")
    print("PASS 123 Lean applications including four different choices of spectators")

if __name__ == "__main__":
    main()
