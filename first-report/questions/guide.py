"""Make a reading guide from the public Lean files. Python 3.10 and the standard library."""
import hashlib, html, re, sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent
SLIDES="https://websites.umich.edu/jchw/SummerSchool2026/SummerSchoolSlides/SummerSchoolSlides-Wawrykow.pdf"
def esc(t):return html.escape(t,quote=True)
def source(file):return (ROOT/(file+'.lean')).read_bytes()
def digest(f):return hashlib.sha256(source(f)).hexdigest()
def highlight(line):
    chunks=re.split(r'(\bdef\b|\blet\b|\btheorem\b|\bProp\b|\bNonempty\b|\bDisjoint\b|\bInjective\b|\btrue\b|\bfalse\b|∧|∀|≠|≤|↔|¬|≃\+|⊆|→|∃)',line)
    return ''.join(('<b>'+esc(s)+'</b>') if i%2 else esc(s) for i,s in enumerate(chunks))
def excerpt(name,start,end,labels):
    lines=source(name).decode('utf8').splitlines()
    assert 1<=start<=end<=len(lines)
    out=[]
    for i in range(start,end+1):
        annotated=next((n for a,b,n in labels if a<=i<=b),0)
        out.append('<span class="ln" data-i="%d" data-r="%d">%s</span>'%(i,annotated,highlight(lines[i-1])))
    return (f'<figure data-source="{name}" data-start="{start}" data-end="{end}">'
       f'<figcaption><a href="{name}.lean#L{start}-L{end}">{name}.lean · {start}–{end}</a>'
       f'<span title="SHA-256 {digest(name)}">{digest(name)[:12]}</span></figcaption>'
       +'<pre><code>'+'\n'.join(out)+'</code></pre></figure>')
def notes(rows):
    return '<ol class="notes">'+''.join(
      f'<li><button class="term" type="button" data-select="{n}" aria-pressed="false"><span>{k}</span> {v}</button></li>'
      for n,k,v in rows)+'</ol>'
CSS="""
*{box-sizing:border-box}
:root{--paper:#fcfbf8;--navy:#172e3e;--ink:#223742;--sea:#006356;--muted:#496371;--line:#d2dad8;--pad:#f0f5f2;--rust:#934223}
html{color:var(--ink);background:var(--paper);font-family:system-ui,sans-serif;font-size:16px;scroll-padding-top:18px}
html:lang(ja){font-family:"Noto Sans JP","Yu Gothic",system-ui,sans-serif}
body{margin:0}
.wrap{width:min(1120px,90%);margin:auto}
a{color:var(--sea);text-underline-offset:.23em;text-decoration-thickness:1px}
a:hover{color:var(--rust)}
a:focus-visible,button:focus-visible,input:focus-visible{outline:3px solid #d88537;outline-offset:4px}
h1,h2,h3,.by{font-family:Georgia,"Noto Serif JP","Yu Mincho",serif;line-height:1.25;color:var(--navy)}
h1{font-size:clamp(1.7rem,4.6vw,3.45rem);margin:.25em 0 .35em;font-weight:600;letter-spacing:-.02em}
h2{font-size:clamp(1.45rem,3.4vw,2.25rem);margin:.4em 0 .6em;font-weight:600}
h3{font-size:1.3rem;margin:1.4em 0 .5em}
p{line-height:1.75;margin:.6em 0}
.lead{font-size:1.12rem;max-width:78ch}
.kicker,.mini,.top,.bottom,figcaption{font-size:.82rem;line-height:1.63}
.kicker{font-weight:700;color:var(--sea);letter-spacing:.085em}
.top,.bottom,figcaption,.line{display:flex;justify-content:space-between;align-items:baseline;gap:12px;flex-wrap:wrap}
.top,.bottom{padding:1.1rem 0;color:var(--muted)}
.top{border-bottom:1px solid var(--line)}
.top nav,.links{display:flex;gap:.9rem;flex-wrap:wrap}
.bottom{border-top:1px solid var(--line);margin-top:1.5rem}
.opening{padding:clamp(1.3rem,4vw,3.6rem) 0 1rem}
.contents{display:flex;flex-wrap:wrap;gap:.9rem 1.9rem;padding:12px 0;margin:12px 0}
.contents a,.links a,.top a{white-space:nowrap}
.sheet{margin:1.75rem 0 3.2rem;padding-top:1.15rem;border-top:2px solid var(--navy);break-inside:auto}
.sheet p{max-width:85ch}
.number{font-variant-numeric:tabular-nums;letter-spacing:0;color:var(--sea);margin-right:.75rem}
.grid{display:grid;grid-template-columns:minmax(0,1.55fr) minmax(260px,1fr);gap:2rem;align-items:start;margin:1.1rem 0}
figure{padding:0;min-width:0;border-left:3px solid var(--sea);background:var(--pad);margin:1rem 0}
.grid>figure{margin:0}
figcaption{font-weight:650;border-bottom:1px solid var(--line);padding:.55rem 1rem}
figcaption span{font-family:Consolas,monospace;font-size:.78rem;font-weight:400;color:var(--muted)}
code,pre{font-family:Consolas,"Cambria Math","DejaVu Sans Mono",monospace}
code{color:#173644}
pre{font-size:.885rem;line-height:1.5;padding:.85rem .65rem .85rem 0;white-space:pre-wrap;overflow-wrap:anywhere;margin:0;tab-size:2;text-align:left;font-variant-ligatures:none}
.ln{display:inline-block;width:100%;vertical-align:top;position:relative;padding-inline-start:3em;min-height:1.5em}
.ln::before{content:attr(data-i);display:inline-block;position:absolute;inset-inline-start:0;width:2.25em;text-align:right;color:#5b7175;user-select:none;font-size:.9em}
.ln b{font-weight:600;color:#005f56}
.ln.mark{background:#fce8bc;box-shadow:0 0 0 1px #fce8bc}
.notes{list-style:none;margin:0;padding:0}
button,input{font:inherit;color:inherit}
button{cursor:pointer}
button.term{display:block;text-align:left;background:none;border:0;border-left:2px solid var(--line);font-size:.97rem;line-height:1.68;padding:.24rem .6rem .45rem 1rem;margin:0 0 .95rem;width:100%}
button.term span{display:block;font-weight:650;color:var(--navy);margin-bottom:.17rem}
button.term:hover,.term[aria-pressed=true]{border-color:#b85a27;background:#fff3d6}
.mini{color:var(--muted);max-width:none!important}
.formula{font-family:Cambria,"Cambria Math","Noto Serif JP",serif;font-size:1.32rem;line-height:1.75;color:#173c50}
table{width:100%;border-collapse:collapse;line-height:1.52;margin:1rem 0;text-align:left}
td,th{padding:.62rem .7rem .62rem 0;border-bottom:1px solid var(--line);vertical-align:top}
th{color:var(--navy);font-weight:650}
tbody th{white-space:nowrap}td:last-child{padding-right:0}
.result{max-width:850px}
.decision{font-weight:650;color:var(--sea)}
.hands{display:grid;grid-template-columns:minmax(190px,286px) 1fr;gap:1.75rem;align-items:center;background:#f1f4f4;padding:1.25rem;margin:1.3rem 0}
svg{display:block;width:100%;height:auto}
.reading{font-size:1.1rem;line-height:1.6}
.reason{min-height:3em;color:var(--muted)}
.examples{display:flex;flex-wrap:wrap;gap:.5rem}
.examples button{padding:.46rem .65rem;border:1px solid #97aaa9;background:white;border-radius:4px;line-height:1.45;font-weight:520;font-size:.92rem}
.examples button.selected{background:var(--sea);color:white}
input[type=range]{accent-color:var(--sea);width:100%;cursor:pointer}
label{display:grid;grid-template-columns:1.2rem 1fr 3rem;align-items:center;gap:1rem;margin:.4rem 0}
output{font-variant-numeric:tabular-nums}
.hint{background:#f6f3ec;padding:1rem 1.2rem;margin:1.25rem 0}
.hint p{margin:0}
.printonly{display:none}
@media(max-width:960px){
 .grid{grid-template-columns:1fr;gap:1.25rem}
 .notes{display:grid;grid-template-columns:1fr 1fr;column-gap:1.3rem}
 .grid>figure{margin:0}
 .ln{width:100%}
}
@media(max-width:620px){
 .wrap{width:91%}
 .top{gap:.4rem}.top nav{gap:.75rem}
 .contents{gap:.35rem 1rem;font-size:.88rem}
 .sheet{margin:1.35rem 0 2.6rem}
 .hands{grid-template-columns:1fr;gap:.76rem;padding:1rem}
 .hands svg{max-width:227px;margin:auto}
 .notes{display:block}
 .notes .term{padding-left:.75rem;font-size:.94rem}
 .formula{font-size:1.08rem}
 h1{font-size:1.82rem}
 h2{font-size:1.45rem}
 h3{font-size:1.19rem}
 pre{font-size:.79rem;line-height:1.57}
 .lead{font-size:1.02rem}
 td,th{font-size:.9rem}
 .result td:nth-child(4),.result th:nth-child(4){display:none}
 .line{display:block}
 .links{gap:.4rem .85rem}
}
@page{size:A4;margin:17mm 18mm 15mm}
@media print{
 html{background:white;font-size:10.5pt;print-color-adjust:exact;-webkit-print-color-adjust:exact}
 .wrap{width:100%}
 a{color:inherit;text-decoration:none}
 .noprint,.opening,.top,.bottom,.contents,.hands{display:none!important}
 .printonly{display:block}
 .paperCases{display:flex;justify-content:space-between;margin-top:10pt;font-size:9pt;text-align:center}
 .paperCases>div{flex:1}
 .paperCases svg{height:75pt;width:auto;margin:0 auto}
 .paperCases small{font-family:Consolas,monospace;color:var(--muted)}
 .sheet{border-top:1.3pt solid var(--navy);margin:0;padding-top:0;break-before:page}
 .sheet:first-of-type{break-before:auto}
 .printhead{display:flex;justify-content:space-between;font-size:8pt;letter-spacing:.045em;border-bottom:1px solid var(--line);padding:5pt 0;color:var(--muted)}
 .grid{display:block;margin:.5rem 0}
 .notes{display:block;margin:.35rem 0}
 .notes button.term{display:block;font-size:10pt;line-height:1.55;border:0;margin:.28rem 0;padding:0}
 .notes button.term span{display:inline;margin:.1rem .45rem .1rem 0}
 .sheet h2{font-size:19pt;margin:12pt 0 8pt}
 .sheet h3{font-size:12pt;margin:10pt 0 5pt}
 .sheet p{line-height:1.6;max-width:none}
 table{margin:.7rem 0}
 td,th{padding:.34rem .55rem .34rem 0;font-size:10pt}
 .result td:nth-child(4),.result th:nth-child(4){display:table-cell}
 figure{margin:8pt 0;border-left:2pt solid var(--sea)}
 figcaption{padding:4pt 8pt;font-size:8.4pt}
 pre{font-size:9.4pt;line-height:1.34;padding:6pt 0}
 .ln{min-height:1.34em}
 .ln.mark{background:none;box-shadow:none}
 .formula{font-size:13pt}
 .mini{font-size:8.9pt}
 .hint{margin:8pt 0;padding:.65rem .9rem}
 .links{display:none}
}
"""
def examples(ja):
    choices=[(1.5,.5,'辺で接触　許容','Shared edge · allowed'),
        (1.5,1.5,'角で接触　許容','Shared corner · allowed'),
        (1.25,1.25,'内部が重なる　不可','Interiors overlap · excluded')]
    out='<div class="paperCases printonly">'
    for x,y,j,e in choices:
        bx=15+40*x
        by=97-40*y
        out+=f"""<div><svg viewBox="0 0 106 108" height="88" xmlns="http://www.w3.org/2000/svg">
        <path d="M15 4 V97 H104" fill="none" stroke="#425467" stroke-width="1.35"/>
        <rect x="15" y="57" width="40" height="40" fill="#c5e8df" stroke="#006356"/>
        <rect x="{bx-20}" y="{by-20}" width="40" height="40" fill="#e8a254" fill-opacity=".63" stroke="#984414"/>
        <circle cx="35" cy="77" r="2" fill="#004e40"/><circle cx="{bx}" cy="{by}" r="2" fill="#652906"/>
        <text x="23" y="72" fill="#004e40" font-size="10">A</text><text x="{bx+5}" y="{by-4}" fill="#652906" font-size="10">B</text></svg>
        <div>{j if ja else e}</div><small>B = ({x}, {y})</small></div>"""
    return out+'</div><p class="mini printonly">'+('いずれも A = (0.5, 0.5) です。図は箱の左下を拡大しています。'if ja else'All three diagrams show the lower-left corner with A = (0.5, 0.5).')+'</p>'


def sandbox(ja):
    def t(a,b):return a if ja else b
    buttons=[(.0+1.5,.5,'辺で接触','Shared edge'),(1.5,1.5,'角で接触','Shared corner'),
        (1.25,1.25,'斜めに重なる','Diagonal overlap'),(3.75,2,'壁の外','Beyond the wall'),(.5,.5,'中心が一致','Same centre')]
    inner=''.join(f'<button type="button" data-x="{x}" data-y="{y}" aria-pressed="false">{t(a,b)}</button>'for x,y,a,b in buttons)
    controls=''.join(f'<label for="pos-{axis}">{axis}<input type="range" min="0" max="4" step=".25" value="{v}" id="pos-{axis}"><output for="pos-{axis}" id="show-{axis}">{v}</output></label>' for axis,v in [('x',1.5),('y',.5)])
    return f"""<div class="hands noprint">
<div><svg viewBox="-25 -24 250 251" aria-label="{t('正方形2枚の配置','Two open squares in the box')}" role="img">
<rect x="0" y="0" width="200" height="200" fill="white" stroke="#263e50" stroke-width="2"/>
<rect x="25" y="25" width="150" height="150" fill="none" stroke="#6c8986" stroke-dasharray="3,4"/>
<rect x="0" y="150" width="50" height="50" fill="#c5e8df" stroke="#006356" stroke-width="1.5"/>
<g id="moving" transform="translate(75 175)">
<rect x="-25" y="-25" width="50" height="50" stroke-width="1.5" stroke="#984414" fill="#e69b52" fill-opacity=".6"/>
<circle r="3.4" fill="#813400"/><text x="7" y="-6" fill="#6c3107" font-size="12">B</text></g>
<circle cx="25" cy="175" r="3.4" fill="#00594f"/><text x="8" y="170" font-size="12" fill="#00594f">A</text>
<g fill="#415868" font-family="Georgia,serif" font-size="12"><text x="-9" y="214">0</text><text x="196" y="214">4</text><text x="-13" y="6">4</text><text x="98" y="217">x</text><text x="-14" y="103">y</text></g></svg>
<p class="mini">{t('破線は中心が動ける範囲。Aの中心は (0.5, 0.5) に固定します。','The dashed square bounds the centres. A is fixed at (0.5, 0.5).')}</p></div>
<div><div class="examples">{inner}</div>{controls}
<div aria-live="polite"><div class="reading" id="truth"></div><div class="reason" id="reason"></div></div>
<noscript>{t('対角例では両軸の差が3/4なので、2枚は重なります。','At an offset of 3/4 on both axes, the squares overlap.')}</noscript>
</div></div>"""
JS="""
const ja=document.documentElement.lang==='ja';
const say=(j,e)=>ja?j:e;
const item=id=>document.getElementById(id);
const x=item('pos-x'),y=item('pos-y');
function update(){
 const a=+x.value,b=+y.value;
 const norm=Math.max(Math.abs(a-.5),Math.abs(b-.5));
 const inside=.5<=a&&a<=3.5&&.5<=b&&b<=3.5;
 const ok=inside&&norm>=1;
 item('moving').setAttribute('transform','translate('+(a*50)+' '+(200-b*50)+')');
 item('show-x').textContent=a.toFixed(2); item('show-y').textContent=b.toFixed(2);
 item('truth').textContent=say('正方形の配置 '+(ok?'○':'×')+'　点の配置 '+(norm>0?'○':'×'),
    'Squares '+(ok?'allowed':'excluded')+' · Points '+(norm>0?'allowed':'excluded'));
 const w=!inside?say('Bの一部が箱から出ます。','B extends past a wall.'):
  norm===0?say('中心が同じなので、点としても許されません。','The centres coincide. Neither space allows this placement.'):
  norm<1?say('両軸の差が1未満で、正方形の内部が重なります。','Both gaps are less than one. The interiors intersect.'):
  norm===1?say('境界だけで触れています。開正方形同士は交わりません。','Only the boundaries touch. The open squares are disjoint.'):
    say('正方形の間に隙間があります。','The squares have a positive gap.');
 item('reason').textContent='max(|Δx|, |Δy|) = '+norm.toFixed(2)+'   '+w;
 for(const b0 of document.querySelectorAll('[data-x]')){
   const on=a===+b0.dataset.x&&b===+b0.dataset.y;
   b0.classList.toggle('selected',on);b0.setAttribute('aria-pressed',String(on));
 }
}
for(const b of document.querySelectorAll('[data-x]'))b.onclick=()=>{x.value=b.dataset.x;y.value=b.dataset.y;update()};
x.oninput=y.oninput=update;update();
for(const b of document.querySelectorAll('.term'))b.addEventListener('click',()=>{
 const box=b.closest('.grid'),on=b.getAttribute('aria-pressed')!=='true';
 box.querySelectorAll('.term').forEach(u=>u.setAttribute('aria-pressed',String(on&&u===b)));
 box.querySelectorAll('.ln').forEach(n=>n.classList.toggle('mark',on&&n.dataset.r===b.dataset.select));
 if(on){
   const at=box.querySelector('.ln.mark');
   if(at&&at.getBoundingClientRect().top<0)at.scrollIntoView({block:'center'});
 }
});
"""

def build(ja):
    def t(a,b):return a if ja else b
    def page(no,title,anchor,body):
        return f"""<section class="sheet" id="{anchor}"><div class="printonly"><div class="printhead"><span>HIKARU NAKASHIMA · HARD SQUARES</span><span>{t('原問題とLean','QUESTION AND LEAN')} · {no} / 4</span></div></div>
        <h2><span class="number">{no:02}</span>{title}</h2>{body}</section>"""
    def grid(a,b):return '<div class="grid">'+a+notes(b)+'</div>'
    def p(j,e):return '<p>'+t(j,e)+'</p>'
    def mini(j,e):return '<p class="mini">'+t(j,e)+'</p>'
    def heading(j,e):return '<h3>'+t(j,e)+'</h3>'
    def ref(file,num,title=None):return f'<a href="{file}.lean#L{num}">{title or file}</a>'
    def slide(k):return f'<a href="{SLIDES}#page={k}">{t(str(k)+"頁","slide "+str(k))}</a>'
    titles=[t("箱に入ること、重ならないこと","An open square in a closed box"),
        t("中心座標で同じ問いを読む","The same question in centre coordinates"),
        t("何が同型で、何が消えるか","Which groups are isomorphic?"),
        t("最短手数はどう数えるか","What counts as a shortest loop?")]
    home=t('原問題とLean','The question and the Lean proof')
    lang=t("ja","en")
    out=f"""<!doctype html><html lang="{lang}"><head><meta charset="utf-8"><link rel="icon" href="data:image/svg+xml,%3Csvg xmlns=%27http://www.w3.org/2000/svg%27 viewBox=%270 0 32 32%27%3E%3Crect width=%2732%27 height=%2732%27 rx=%275%27 fill=%27%23132f42%27/%3E%3Cpath fill=%27%23fff8e8%27 d=%27M5 5h10v10H5zM17 17h10v10H17z%27/%3E%3Cpath fill=%27%236cd2b3%27 d=%27M17 5h10v10H17z%27/%3E%3C/svg%3E">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="author" content="Hikaru Nakashima">
<meta name="description" content="{home} · 12 and 13 labelled squares in a 4 × 4 box.">
<title>{home} · Hikaru Nakashima</title><style>{CSS}</style></head>
<body><div class="wrap">
<header class="top"><span>HIKARU NAKASHIMA &nbsp; / &nbsp; HARD SQUARES</span>
<nav><a href="../paper/squares.pdf">{t('本論','Paper')}</a>
<a href="../supplement/fixed.pdf">{t('補遺','Supplement')}</a>
<a href="{t('index.html','ja.html')}" hreflang="{t('en','ja')}">{t('English','日本語')}</a></nav></header>
<main>
<div class="opening"><div class="kicker">{t('4×4の箱と番号付き正方形','LABELLED SQUARES IN A 4 × 4 BOX')}</div>
<h1>{t('Leanで何を証明したか','What exactly does Lean prove?')}</h1>
<p class="lead">{t('証明を読む前に、まず定理の意味を確かめます。出題スライドの図形、中心座標の式、Leanの型を照らし合わせます。','Before reading the proof, check the statement. Compare the physical squares, the coordinate inequalities and the type of the theorem.')}</p>
<p class="mini">{t('各解説を選ぶと、対応するソース行を示します。抜粋は同梱のLeanファイルから取得しました。','Select an explanation to highlight its lines. All excerpts come directly from the included Lean sources.')}</p>
<nav class="contents">{''.join(f'<a href="#{a}">0{n}　{b}</a>'for n,(a,b)in enumerate(zip(['physical','coordinates','answer','length'],[t('図形','Squares'),t('座標','Coordinates'),t('結論','Answers'),t('手数','Length')]),1))}</nav></div>"""
    out+=page(1,titles[0],'physical',
     p(f'N. Wawrykowの出題スライドでは、{slide(10)}に空間の定義、{slide(60)}に12枚と13枚の問いがあります。箱は閉じた [0, 4]²、駒は各軸に平行な一辺1の開正方形です。中心は格子点に限りません。',
       f'N. Wawrykow defines the space on {slide(10)} and asks about twelve and thirteen squares on {slide(60)}. Each tile is an axis-parallel open unit square inside the closed box [0, 4]². Centres can move continuously.')
     +grid(excerpt('OpenSquares',17,30,[(17,20,1),(22,24,2),(26,28,3),(29,30,4)]),[
       (1,t('17–20　壁と辺','17–20　Walls and edges'),t('箱には等号があり、駒の内部は厳密不等号です。壁や隣の駒の境界に触れられます。','The box includes its boundary. Each tile uses strict inequalities. Touching a wall or a neighbouring edge is allowed.')),
       (2,t('22–24　配置の条件','22–24　Legal placements'),t('すべての駒が箱の部分集合で、異なる2枚は共通点をもちません。','Every open tile lies in the box. No two open tiles share a point.')),
       (3,t('26–28　番号を保つ','26–28　Labels persist'),t('Fin n → ℂ は番号ごとの中心の組です。行き先 P で求めるのは、中心同士が異なることだけです。','A function Fin n → ℂ records one centre for each label. P requires distinct centres and has no walls.')),
       (4,t('29–30　何の同型か','29–30　A group comparison'),t('各部分空間の一次特異ホモロジーに、加法群の同型が存在するかを問います。','Use first singular homology with coefficients A. Nonempty and ≃+ ask whether an additive isomorphism exists.'))])
     +heading('2枚で境界を試す','Try the boundary cases')
     +p('横と縦の差がともに 3/4 なら、中心のユークリッド距離は1より大きくても内部が重なります。横の差がちょうど1なら、縦の差が0でも接触は許されます。','Offsets of 3/4 in both directions put the centres more than one unit apart in Euclidean distance, yet the tiles overlap. A horizontal offset of exactly one allows contact even at identical heights.')
     +sandbox(ja)+examples(ja)
     +mini('この例では配置の条件を試します。次頁からは12枚と13枚について、定理の型を読みます。','The example illustrates membership only. The next sections examine the types of the two homology results.'))
    out+=page(2,titles[1],'coordinates',
      p('図形で書いた条件を、中心の実部と虚部に関する不等式に直します。下の定義では距離を、複素数の差を取ってから軸ごとに読みます。',
        'Translate the physical conditions into inequalities on the centres. In this version the real and imaginary parts are taken after forming the complex difference.')
      +grid(excerpt('Readback',15,26,[(15,16,1),(17,18,2),(19,20,3),(21,23,4),(25,26,5)]),[
        (1,t('15–16　量化','15–16　Quantifiers'),t('n は枚数、A は係数群。部分空間 S はその n 個の中心の組から作ります。','n counts labels and A is the coefficient group. S is a subspace of ordered n-tuples.')),
        (2,t('17–18　壁から半辺','17–18　Half a side'),t('各中心の両座標が 1/2 以上 7/2 以下。0 や 4 は箱の壁の座標です。','Each coordinate lies between 1/2 and 7/2, inclusive. The walls of the box are at 0 and 4.')),
        (3,t('19–20　少なくとも一軸','19–20　At least one axis'),t('最大値が1以上なら、一方の軸だけで分離しても十分です。等号は許されます。','A maximum of at least one means that separation on a single axis suffices. Equality is allowed.')),
        (4,t('21–23　空間と次数','21–23　Space and degree'),t('TopCat.of は各部分空間の位相を使います。1 はホモロジーの次数です。','TopCat.of uses the induced topology of the subtype. The 1 in singularHomologyFunctor is the degree.')),
        (5,t('25–26　整数での答え','25–26　Integer answers'),t('∧ は「かつ」、¬ は否定。右の問い全体を否定しているので、13枚ではどの加法群同型も存在しません。','The negation applies to the entire second existence statement. At thirteen labels it rules out every additive isomorphism.'))])
      +heading('なぜ同じ問いになるのか','Why the two formulations agree')
      +p(f'壁の条件は {ref("Touching",13,"wall_test")}、2枚の条件は {ref("Touching",53,"pair_test")} で双方向に証明します。両方の軸で差が1未満なら、中点がどちらの開正方形にも入ります。逆に、共通点があれば三角不等式から両軸の差は1未満です。',
         f'The proofs {ref("Touching",13,"wall_test")} and {ref("Touching",53,"pair_test")} go in both directions. If both coordinate gaps are below one, the midpoint lies inside both tiles. Conversely a common interior point forces both gaps below one by the triangle inequality.')
      +p(f'旧来の証明は各正方形の両座標が最小の頂点を使います。(1/2, 1/2) の平行移動が {ref("Coordinates",85,"translate")} で、移動した後の中心写像が一致することを {ref("Coordinates",118,"sameMap")} が示します。',
         f'The longer proof uses the corner with both coordinates minimal. Adding (1/2, 1/2) is the homeomorphism {ref("Coordinates",85,"translate")}. The equality of the two maps into the plane is {ref("Coordinates",118,"sameMap")}.')
      +mini('OpenSquares.lean と PrizeQuestions.lean の読み込み先は Mathlib だけです。どちらも分類定理から独立に確認できます。','OpenSquares.lean and PrizeQuestions.lean import only Mathlib. Both can be inspected before the classification proof.'))
    out+=page(3,titles[2],'answer',
      p('元の問いは係数を明記していません。整数を基本にし、有理数と2元体でも同じ式を検査しました。',
        'The slide does not specify coefficients. We take integers first and then check the same questions with rational and binary coefficients.')
      +excerpt('GeometricAnswers',14,24,[])
      +'<table class="result"><thead><tr><th>'+t('係数','Coefficients')+'</th><th>'+t('12枚','12 labels')+'</th><th>'+t('13枚','13 labels')+'</th><th>'+t('13枚の中心写像の核','Kernel at 13')+'</th></tr></thead><tbody>'
      +''.join('<tr><th>'+k+'</th><td>'+t('同型','Yes')+'</td><td>'+v+'</td><td>'+b+'</td></tr>'for k,v,b in [('ℤ',t('非同型','No'),'ℤ/2'),('ℚ',t('同型','Yes'),'0'),('𝔽₂',t('非同型','No'),'𝔽₂')])+'</tbody></table>'
      +heading('ある同型の存在と、指定した写像の性質','Existence versus a specified map')
      +p('群が同型でも、選んだ準同型が同型とは限りません。たとえば整数から整数への2倍写像は全射ではありません。本論の定理1は、中心をそのまま点とみなす写像が実際に何をするかまで決定します。',
        'Even two copies of the same group admit maps that fail to be isomorphisms. For example, doubling on the integers is not onto. Theorem 1 identifies the actual homomorphism induced by the inclusion.')
      +'<div class="formula">12 &nbsp; ℤ⁶⁶ → ℤ⁶⁶ &nbsp; v ↦ v<br>13 &nbsp; ℤ⁷⁸ ⊕ ℤ/2 → ℤ⁷⁸ &nbsp; (v, ε) ↦ v</div>'
      +p(f'座標と写像を一緒に見るには {ref("Answers",68,"integer_coordinates")}、任意の係数群 A では {ref("Answers",23,"inclusion_maps")} を参照してください。13枚の核は A/2A です。2倍写像が全射なら消えます。',
         f'See {ref("Answers",68,"integer_coordinates")} for the map in coordinates and {ref("Answers",23,"inclusion_maps")} for arbitrary coefficients A. At thirteen labels the kernel is A/2A, which vanishes precisely when doubling is onto.')
      +heading('反例のどこまでを手で確かめられるか','How much of the obstruction can be checked by hand?')
      +p('本論5–6頁で、各駒が来た道を戻る8手のループを考えます。点のままなら縮められますが、正方形の一次ホモロジーでは符号が −1 です。巻き数の写像は全射なので、整数係数の2群が非同型だと分かります。核がちょうど位数2であるという上界には、さらに9枚の帯の計算を使います。',
         'On pages 5–6 each of two tiles retraces its path in an eight-slide loop. Its point braid contracts, yet its sign is −1. Surjectivity of winding then rules out an abstract integral isomorphism. Determining the full kernel also requires the nine-tile strip calculation.')
      +'<p class="links"><a href="../docs/index.html">'+t('8手を動かす','Explore the loop')+'</a><a href="../paper/squares.pdf#page=6">'+t('本論6頁','Paper, p. 6')+'</a></p>')
    out+=page(4,titles[3],'length',
      p('手数を数えるときに初めて格子を使います。1手は1枚の駒を上下左右の隣の空きへ1マス動かすことです。初期盤面はラベル順に並べた13個の位置です。各手は移動元と移動先を指定します。',
        'The slide metric uses a grid. One step moves a single tile into a vacant horizontal or vertical neighbour. The list of thirteen sites is in label order. Each move names its source and destination.')
      +excerpt('PrescribedStart',26,37,[])
      +excerpt('PrescribedStart',144,146,[])
      +p(f'{ref("PrescribedStart",72,"Attainable")} は全ラベルが戻り、正方形での類が非零、点での像が零となる長さだけを集めます。IsLeast は上界を達成する手順の存在と、もっと短い手順がないことの両方を含みます。',
         f'{ref("PrescribedStart",72,"Attainable")} requires every label to return, a nonzero class of squares and a zero image for points. IsLeast asserts existence at the stated length and excludes every smaller length.')
      +'<table><thead><tr><th>'+t('最短手数','Minimum')+'</th>'+''.join(f'<th>{x}</th>'for x in range(8,20,2))+'</tr></thead><tbody><tr><th>'+t('空きの組','Triples')+'</th>'+''.join(f'<td>{x}</td>'for x in (40,144,216,116,40,4))+'</tr></tbody></table>'
      +p('十字形に3個の空きを集める最小手数を d とすると、通常は 8 + 2d 手です。16配置だけは2手節約できます。d の計算で別の補正が要る4配置と区別します。最長の18手は三隅が空いた4配置だけです。',
         'Let d be the minimum distance to put all three vacancies in one cross. Usually the answer is 8 + 2d. Sixteen triples save two slides. A separate four-triple exception occurs in computing d. The four triples of corners are the only starts needing eighteen slides.')
      +p(f'{ref("StraightGap",112,"shortest_and_clear")} は同じ最短手順を直線で戻す途中の中心間距離も扱います。最大ノルムで少なくとも 1/3 です。これは特定の手順に対する保証です。',
         f'{ref("StraightGap",112,"shortest_and_clear")} gives a maximum-norm separation of at least 1/3 during straight contraction of the same optimal word. This guarantee concerns the chosen word.')
      +heading('自分で再検証するには','Replay the proof')
      +mini('同梱の questions/README.ja.md に実行手順があります。定義のみ、13枚の反例、二つの問い、全定理の順で範囲を選べます。Leanは書かれた型の証明を検査します。出題文との一致は、上記の定義を人が照合してください。',
        'See questions/README.md for the checks of the definitions, the obstruction, the two answers or the whole proof. Lean checks proofs at the stated types. Readers must compare those types with the intended question.')
      +'<p class="links"><a href="../supplement/fixed.pdf">'+t('補遺','Supplement')+'</a><a href="'+t('README.ja.md','README.md')+'">'+t('検証手順','Verification instructions')+'</a></p>')
    out+=f"""</main><footer class="bottom"><span>Hikaru Nakashima · 2026</span><span>{t('数学的解説と自作図','Exposition and original figures')} · <a href="https://creativecommons.org/licenses/by-sa/4.0/">CC BY-SA 4.0</a></span>
    <a href="#physical">{t('先頭へ','Back to the first definition')}</a></footer></div><script>{JS}</script></body></html>"""
    return out if ja else out.replace('\u3000',' ')
if __name__=='__main__':
    for ja in [True,False]:
        raw=build(ja).encode('utf8')
        p=ROOT/('ja.html' if ja else 'index.html')
        if '--check' in sys.argv:
            if p.read_bytes()!=raw:raise SystemExit('Stale excerpt or layout '+p.name)
            print('Verified',p.name,len(raw))
        else:p.write_bytes(raw)
