"""Improve copying of formulas from the reference Tectonic PDF.
Optional. No drawing instructions or page contents are changed.
Usage: python paper/textmap.py typeset.pdf searchable.pdf
"""
from pathlib import Path
import argparse
from pypdf import PdfReader, PdfWriter
from pypdf.generic import ContentStream, DecodedStreamObject, NameObject

SIGNS={
    'bar':'|','bardbl':'‖',
    'hatwide':'ˆ','zeta':'ζ','gamma':'γ','epsilon1':'ϵ','theta':'θ','pi':'π','chi':'χ',
    'arrowhookleft':'↪','period':'.','comma':',','less':'<','slash':'/',
    'greater':'>','lscript':'ℓ','minus':'−','periodcentered':'⋅',
    'plusminus':'±','circleplus':'⊕','lessequal':'≤','greaterequal':'≥',
    'arrowright':'→','similarequal':'≃','element':'∈','triangle':'△',
    'negationslash':'̸','mapsto':'↦','floorleft':'⌊','floorright':'⌋',
    'braceleft':'{','braceright':'}','angbracketleft':'⟨','angbracketright':'⟩',
    'radical':'√','parenleftbig':'(','parenrightbig':')','braceleftBigg':'{',
    'bracelefttp':'⎧','braceleftbt':'⎩','braceleftmid':'⎨','braceex':'⎪',
    'summationtext':'∑','producttext':'∏','bracehtipdownleft':'⏟',
    'bracehtipdownright':'⏟','bracehtipupleft':'⏟','bracehtipupright':'⏟',
    'emptyset':'∅','circlemultiply':'⊗','multiply':'×','phi':'ϕ','partialdiff':'∂'}
FACES={'CMMI10','CMEX10','CMSY10','MSBM10','EUFM10'}


def enc(face,glyph):
    if glyph in SIGNS:
        return SIGNS[glyph]
    if face=='MSBM10':
        return {'C':'ℂ','F':'𝔽','Q':'ℚ','Z':'ℤ'}[glyph]
    if face=='EUFM10':
        return {'S':'𝔖'}[glyph]
    if len(glyph)==1 and glyph.isalpha():
        return glyph
    raise ValueError('unrecognized glyph '+glyph)


def mapping(face,slots,glyphs):
    if len(slots)!=len(glyphs) or not slots or max(slots)>255:
        raise ValueError('unexpected subset for '+face)
    lines=['/CIDInit /ProcSet findresource begin','12 dict begin','begincmap',
           '/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def',
           '/CMapName /'+face+'-UCS def','/CMapType 2 def','1 begincodespacerange',
           '<00> <FF>','endcodespacerange',str(len(slots))+' beginbfchar']
    for code,glyph in zip(sorted(slots),glyphs):
        if face=='CMMI10' and len(glyph)==1 and code!=ord(glyph):
            raise ValueError('subset ordering mismatch')
        char=enc(face,glyph)
        lines.append('<%02X> <%s>'%(code,char.encode('utf-16be').hex().upper()))
    lines.extend(['endbfchar','endcmap','CMapName currentdict /CMap defineresource pop','end','end',''])
    return '\n'.join(lines).encode('ascii')


def convert(src,dest):
    if src.resolve()==dest.resolve():
        raise ValueError('separate input and output required')
    pdf=PdfReader(src)
    slots={}
    for p in pdf.pages:
        face=None
        for args,command in ContentStream(p.get_contents(),pdf).operations:
            if command==b'Tf':
                face=p['/Resources']['/Font'][args[0]]['/BaseFont'].split('+')[-1]
            elif command in (b'Tj',b'TJ') and face in FACES:
                for part in (args[0] if command==b'TJ' else [args[0]]):
                    if isinstance(part,(str,bytes)):
                        slots.setdefault(face,set()).update(part.original_bytes if isinstance(part,str) else part)
    if not {'CMMI10','CMSY10'}.issubset(slots) or not set(slots)<=FACES:
        raise ValueError('renderer differs from reference build')
    writer=PdfWriter(clone_from=pdf)
    seen=set()
    for p in writer.pages:
        for ref in p['/Resources']['/Font'].values():
            f=ref.get_object()
            name=f['/BaseFont'].split('+')[-1]
            if name not in FACES or ref.idnum in seen:
                continue
            seen.add(ref.idnum)
            names=f['/FontDescriptor']['/CharSet'].strip('/').split('/')
            stream=DecodedStreamObject()
            stream.set_data(mapping(name,slots[name],names))
            f[NameObject('/ToUnicode')]=writer._add_object(stream)
    writer.write(dest)
    out=PdfReader(dest)
    if not all(a.get_contents().get_data()==b.get_contents().get_data()
               for a,b in zip(pdf.pages,out.pages)) or len(pdf.pages)!=len(out.pages):
        raise ValueError('page content changed')
    required='ℤ⊕≤ℂ' if 'EUFM10' in slots else '≤' 
    if not all(ch in out.pages[0].extract_text() for ch in required):
        raise ValueError('missing Unicode character')
    print(len(pdf.pages),'page streams unchanged,',len(seen),'font maps added or refined')


if __name__=='__main__':
    cmd=argparse.ArgumentParser()
    cmd.add_argument('source',type=Path)
    cmd.add_argument('output',type=Path)
    a=cmd.parse_args()
    convert(a.source,a.output)
