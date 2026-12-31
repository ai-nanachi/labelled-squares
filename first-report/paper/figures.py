"""Optional. Regenerate the original vector illustrations with ReportLab."""
from pathlib import Path
from math import hypot
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase.pdfmetrics import stringWidth, registerFont
from reportlab.pdfbase.ttfonts import TTFont
import reportlab
fonts=Path(reportlab.__file__).resolve().parent/'fonts'
for name in ['Vera','VeraBd']:
    registerFont(TTFont(name, str(fonts/(name+'.ttf'))))

ROOT=Path(__file__).resolve().parent
navy='#132F45'
slate='#456779'
sea='#006E62'
ochre='#9E461B'
blue='#27598B'
muted='#C6D4DB'
ice='#EBF1F4'
light='#FFFFFF'
wide=450


def figure(name,h,title):
    c=Canvas(str(ROOT/(name+'.pdf')),pagesize=(wide,h),invariant=1,initialFontName='Vera')
    c.setTitle(title)
    c.setAuthor('Hard squares')
    return c


def text(c,x,y,t,size=10,col=navy,bold=False,align='center',width=None):
    font='VeraBd' if bold else 'Vera'
    size*=.91
    s=str(t)
    if width is not None and stringWidth(s,font,size)>width:
        raise ValueError(s)
    c.setFont(font,size)
    c.setFillColor(HexColor(col))
    {'center':c.drawCentredString,'left':c.drawString,'right':c.drawRightString}[align](x,y,s)


def segment(c,x,y,u,v,col,line=1.2,dash=None):
    c.saveState()
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(line)
    if dash:
        c.setDash(*dash)
    c.line(x,y,u,v)
    c.restoreState()


def arrow(c,x,y,u,v,col,line=1.2,gap=7,head=4):
    a,b=u-x,v-y
    n=hypot(a,b)
    a,b=a/n,b/n
    u,v=u-gap*a,v-gap*b
    segment(c,x+gap*a,y+gap*b,u,v,col,line)
    for s in (-1,1):
        segment(c,u,v,u-a*head+s*b*head*.58,v-b*head-s*a*head*.58,col,line)


def field(c,x0,y0,p,holes,filled=None,numbers=True,fill=ice):
    if filled is None: filled={}
    def xy(i):
        return x0+(i%4)*p,y0-(i//4)*p
    for i in range(16):
        x,y=xy(i)
        color=filled.get(i,fill)
        hole=i in holes
        c.setLineWidth(.8)
        c.setStrokeColor(HexColor(muted))
        c.setFillColor(HexColor(light if hole else color))
        c.roundRect(x-p/2+1,y-p/2+1,p-2,p-2,2,stroke=int(hole),fill=1)
        if numbers:
            text(c,x,y-3.3,i,9.8,slate if hole else (navy if i not in filled else light),not hole)
    return xy


def boards():
    c=figure('boards',159,'Two four by four configurations')
    def show(x,k,caption,m,holes,filled):
        text(c,x,141,k,10.7,navy,True)
        xy=field(c,x-40.5,118,27,holes,filled)
        for i,j,sign in m:
            a,b=xy(i)
            u,v=xy(j)
            # Draw a fine white edge around arrows crossing occupied sites.
            arrow(c,a,b,u,v,light,2.8,7.4,3.15)
            arrow(c,a,b,u,v,navy,1.15,7.4,3.15)
        text(c,x,6,caption,9,slate,False,width=202)
    show(111,'Twelve tiles', 'Corner exchange  t',
         [(2,6,sea),(3,2,sea),(6,7,sea),(7,3,sea)],{0,1,6,7},{2:sea,3:sea})
    show(338,'Thirteen tiles','Exchanges  A  and  B  share vacancy 5',
         [(1,5,sea),(0,1,sea),(5,4,sea),(4,0,sea),(10,6,ochre),(9,10,ochre),(6,5,ochre),(5,9,ochre)],
         {4,5,6},{0:sea,1:sea,9:ochre,10:ochre})
    segment(c,225,27,225,140,muted,.6)
    c.save()


def snake():
    c=figure('snake',150,'Rank decomposition of a downward slide')
    x0=21
    y0=126
    p=33
    order=[0,1,2,3,7,6,5,4,8,9,10,11,15,14,13,12]
    def xy(i):
        return x0+i%4*p,y0-i//4*p
    for i,j in zip(order,order[1:]):
        segment(c,*xy(i),*xy(j),muted,2)
    a,b=1,5
    for i in range(16):
        x,y=xy(i)
        col=sea if i==a else ochre if i==b else slate
        c.setFillColor(HexColor(col if i in (a,b) else ice))
        c.circle(x,y,9,fill=1,stroke=0)
        text(c,x,y-3,i,9,light if i in (a,b) else navy,True)
    arrow(c,*xy(a),*xy(b),sea,1.45,9.7)
    text(c,160,130,'One example in the reading order',10.5,navy,True,'left')
    text(c,160,112,'A tile moves from site 1 to the vacancy at site 5.',9.4,slate,False,'left')
    for idx,(lab,lo,hi,col) in enumerate([('L',0,0,blue),('tile',1,1,sea),('M',2,5,slate),
                                          ('hole',6,6,ochre),('R',7,15,blue)]):
        l=164+lo*17.8
        r=164+hi*17.8
        for u in range(lo,hi+1):
            x=164+u*17.8
            text(c,x,85,order[u],8.5,col,True)
        segment(c,l-6,79,r+6,79,col,1.2)
        text(c,(l+r)/2,66,lab,8.2,col,True)
    text(c,160,40,'Only the occupied sites contribute to rank.',9.6,navy,True,'left')
    text(c,160,23,'The moving tile passes exactly the tiles in M.',9.5,slate,False,'left')
    text(c,160,9,'The two endpoints are outside all three intervals.',9.5,slate,False,'left')
    c.save()


def glue():
    c=figure('glue',137,'Two nine-tile strips and the two half boards')
    def sub(x,k,title,colors):
        text(c,x,123,title,10,navy,True)
        xy=field(c,x-33,104,22,{4,5,11},colors,numbers=False)
        for label,i in enumerate([0,1,2,3,7,6,8,9,10,15,14,13,12],1):
            a,b=xy(i)
            text(c,a,b-3,label,9,light if i in colors else navy,True)
        text(c,x,9,k,8.8,slate)
    sub(75,'Ranks 1 to 9','Top strip',{j:sea for j in range(12)})
    sub(225,'Ranks 5 to 13','Bottom strip',{j:ochre for j in range(4,16)})
    sub(375,'Six tiles above, seven below','Disjoint halves',{j:sea if j<8 else ochre for j in range(16)})
    c.save()



def tour():
    c=figure("tour",171,"A vacancy circuit and its effect after a single exchange")
    ring=[4,8,12,13,9,10,14,15,11,7,3,2,1,0,4]
    fixed=[1,2,3,7,11,15,14,10,9,13,12,8,1]
    def panel(mid,title,caption,cycle,col):
        text(c,mid,156,title,11.3,navy,True)
        xy=field(c,mid-45,132,30,{4,5,6},{0:ochre} if cycle==fixed else {},numbers=False)
        for a,b in zip(cycle,cycle[1:]):
            x,y=xy(a)
            u,v=xy(b)
            arrow(c,x,y,u,v,col,1.48,8.6,3.65)
        for i in range(16):
            x,y=xy(i)
            if i in (5,6) or i==4 and cycle==fixed:
                continue
            if i==4:
                c.setLineWidth(1.3)
                c.setStrokeColor(HexColor(sea))
                c.circle(x,y,7.1,stroke=1,fill=0)
            text(c,x,y-3.1,i,9.6,light if i==0 and cycle==fixed else col if i==4 else navy,True)
        text(c,mid,7,caption,9.6,slate,width=215)
    panel(112,"A vacancy moves from site 4","The next tile slides against the arrow",ring,sea)
    segment(c,225,11,225,149,muted,.65)
    panel(338,"The label permutation after CA","Arrows give destinations. Site 0 is fixed.",fixed,sea)
    c.save()


def cross():
    c=figure('cross',142,'The eight slides of the two moving tiles')
    now={1:1,9:9}
    for panel,(label,target) in enumerate([(1,6),(9,4),(1,1),(9,9)]):
        mid=57+112*panel
        f=now[label]
        text(c,mid,128,'Slides %d and %d'%(2*panel+1,2*panel+2),10.6,navy,True)
        tones={1:sea,9:ochre}
        holes={1,4,5,6,9}-set(now.values())
        xy=field(c,mid-33,105,22,holes,{v:tones[k] for k,v in now.items()},numbers=False)
        for k,i in now.items():
            x,y=xy(i)
            text(c,x,y-3.25,k,10.2,light,True)
        for u,v in [(f,5),(5,target)]:
            x,y=xy(u)
            x1,y1=xy(v)
            arrow(c,x,y,x1,y1,light,3.1,6.0,3.6)
            arrow(c,x,y,x1,y1,tones[label],1.55,5.7,3.8)
        x,y=xy(5)
        text(c,x,y-2.85,5,8.3,slate)
        x,y=xy(target)
        text(c,x,y-2.85,target,8.3,slate)
        text(c,mid,9,'Tile %d   /   %d to %d'%(label,f,target),9.0,tones[label],True,width=108)
        now[label]=target
    c.save()


def hexagons():
    from math import cos,sin,pi
    c=figure('hexagons',142,'The two possible ways to fill a six-step circuit')
    def panel(x,style,title):
        y=63
        text(c,x,129,title,10.2,navy,True,width=137)
        def xy(i,k):
            a=pi*(3-i)/3
            return x+k*cos(a),y+k*sin(a)
        def poly(seq,tone):
            p=c.beginPath()
            p.moveTo(*seq[0])
            for q in seq[1:]:p.lineTo(*q)
            p.close()
            c.setFillColor(HexColor(tone))
            c.drawPath(p,stroke=0,fill=1)
        tone=['#DBEEEA','#E6EEF7','#F6E9DF']
        if style==0:
            for k in range(2):poly([xy(3*k+i,42) for i in range(4)],tone[k])
            segment(c,*xy(0,42),*xy(3,42),sea,1.5)
        else:
            for i in range(3):
                j=2*i+style-1
                poly([(x,y)]+[xy(j+k,42) for k in range(3)],tone[i])
                segment(c,x,y,*xy(j,42),sea,1.35)
            c.setFillColor(HexColor(sea))
            c.roundRect(x-13,y-7.9,26,15.8,2.6,fill=1,stroke=0)
            text(c,x,y-3,'010' if style==1 else '101',9.4,light,True)
        for i in range(6):
            segment(c,*xy(i,42),*xy(i+1,42),navy,1.35)
        for i in range(6):
            a,b=xy(i,42)
            c.setFillColor(HexColor(navy))
            c.circle(a,b,2.65,fill=1,stroke=0)
            a,b=xy(i,54 if i%3 else 57)
            text(c,a,b-3,['000','100','110','111','011','001'][i] if style else 'abcdef'[i],9.8,navy,True)
    panel(74,0,'A chord')
    panel(225,1,'First possible filling')
    panel(376,2,'Second possible filling')
    c.save()

def distances():
    c=figure('distances',117,'Minimum lengths at four initial boards')
    for x,h,d,n,note in [(56,[4,5,6],0,8,'Cross'),
                         (168,[0,1,4],2,12,'Blocked corner'),
                         (280,[0,3,5],3,12,'Two-step saving'),
                         (392,[0,3,12],5,18,'Three corners')]:
        text(c,x,104,note,10.1,navy,True,width=104)
        xy=field(c,x-30,88,20,h,{},False)
        for i in h:
            a,b=xy(i)
            c.setLineWidth(.95)
            c.setStrokeColor(HexColor(sea if d!=3 else ochre))
            c.roundRect(a-9,b-9,18,18,2,fill=0,stroke=1)
            text(c,a,b-2.9,i,9.4,sea if d!=3 else ochre,True)
        text(c,x,4,'d = %d   /   %d slides'%(d,n),10,ochre if d==3 else sea,True)
    c.save()


def fork():
    c=figure('fork',70,'A twelve-slide loop through two adjacent branch sites')
    xy={1:1,2:2,6:6,4:4,7:7}
    w=[(1,5),(2,1),(6,2),(2,3),(1,2),(5,1),
       (1,0),(2,1),(3,2),(2,6),(1,2),(0,1)]
    for j in range(5):
        x=45+j*90
        text(c,x,55,'Start' if j==0 else 'After '+str(j*3),10.2,navy,True)
        for i in range(8):
            a,b=x+19*(i%4-1.5),37-19*(i//4)
            color={1:sea,2:blue,6:ochre,4:ice,7:ice,None:light}[xy.get(i)]
            c.setStrokeColor(HexColor(muted))
            c.setFillColor(HexColor(color))
            c.setLineWidth(.9)
            c.roundRect(a-8.5,b-8.5,17,17,2,stroke=int(i not in xy),fill=1)
            if i in xy:
                text(c,a,b-3,xy[i],10.1,slate if i in (4,7) else light,True)
        for a,b in w[3*j:3*j+3]:
            if b in xy:raise ValueError('collision')
            xy[b]=xy.pop(a)
    if any(i!=label for i,label in xy.items()):raise ValueError('endpoint')
    c.save()

if __name__=='__main__':
    base=ROOT
    ROOT=base.parent/'supplement'
    distances()
    fork()
    ROOT=base
    cross()
    (ROOT.parent/'supplement'/'cross.pdf').write_bytes((ROOT/'cross.pdf').read_bytes())
    hexagons()
    tour()
    boards()
    snake()
    glue()
