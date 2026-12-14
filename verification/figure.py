"""Generate the diagram in Section 3 using the actual smoothed tent profile."""
import math
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import reportlab
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

def g0(z):
    T=lambda x:max(.2-abs(x),0.)
    return T(z-.25)-T(z+.25)-(T(z-.75)-T(z+.75))/3
w=[(i/8000.,math.exp(-1/(1-(i/200.)**2))) for i in range(-199,200)]
mass=sum(a for i,a in w)
def g(z):
    return sum(a*g0(z-i) for i,a in w)/mass
for k in ('Vera','VeraBd'):
    pdfmetrics.registerFont(TTFont(k,str(Path(reportlab.__file__).parent/'fonts'/(k+'.ttf'))))
root=Path(__file__).resolve().parents[1]
c=Canvas(str(root/'src'/'cells.pdf'),pagesize=(504,166),invariant=1)
c.setTitle('A spatial profile and two temporal quadratures')
c.setAuthor('Zongzheng Zhang')
navy='#192F4C'
gray='#485971'
grid='#DCE4E9'
teal='#006F72'
amber='#B44821'
def lab(x,y,s,font='Vera',sz=8,col=gray,align=0):
    c.setFillColor(HexColor(col))
    c.setFont(font,sz)
    (c.drawString,c.drawCentredString,c.drawRightString)[align](x,y,s)
def segment(x,y,u,v,col=grid,th=.6,dash=None):
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(th)
    c.setDash(dash or [])
    c.line(x,y,u,v)
def curve(l,fn,col,scale=1):
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(1.6)
    c.setDash([])
    p=c.beginPath()
    for i in range(801):
        t=i/800.
        (p.lineTo if i else p.moveTo)(l+203*t,78+44*fn(t)*scale)
    c.drawPath(p)
for left,txt,ys,xs,xlabel in [
    (32,'A    Smoothed spatial profile', ['-0.2','0','0.2'],['-1','-0.5','0','0.5','1'],'Cell coordinate z'),
    (286,'B    Quarter-period offset',['-1','0','1'],['0','0.25','0.50','0.75','1'],'Time / period')]:
    lab(left,151,txt,'VeraBd',10,navy)
    for j,label in enumerate(ys):
        y=34+44*j
        segment(left,y,left+203,y,grid if j!=1 else '#9EAFBB')
        lab(left-5,y-2.6,label,align=2)
    for i,k in enumerate(xs):
        x=left+203*i/4
        segment(x,31,x,125)
        lab(x,18,k,align=1)
    lab(left+101.5,3,xlabel,sz=8.6,align=1)
curve(32,lambda t:g(2*t-1),teal,5)
curve(286,lambda t:math.cos(2*math.pi*t),teal)
curve(286,lambda t:math.sin(2*math.pi*t),amber)
segment(286,122,489,122,navy,1.15,[3,2])
for l,col,label in [(32,teal,'g(z)'),(286,teal,'cosine'),(345,amber,'sine'),(392,navy,'total speed squared')]:
    segment(l,137,l+11,137,col,1.5,[3,2] if col==navy else [])
    lab(l+14,134.5,label,sz=7.45,col=col)
c.showPage()
c.save()
