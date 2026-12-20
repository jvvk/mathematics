"""Draw three bundles for the sharpness construction with ReportLab."""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from math import cos, sin, pi

target=Path(__file__).with_name('bundles.pdf')
c=canvas.Canvas(str(target), pagesize=(390,124), invariant=True)
c.setTitle("Three bundles terminating at punctured surfaces")
ink='#192D46'
blue='#205D8F'
red='#A94323'
cols=[blue,ink,red]
# The routing reverses the order in three distinct switches.
levels=[23,62,101]
for j in range(3):
    col=HexColor(cols[j])
    c.setStrokeColor(col)
    c.setFillColor(col)
    for wire in range(4):
        d=(wire-1.5)*4.6
        p=c.beginPath()
        p.moveTo(16,levels[j]+d)
        c.circle(16,levels[j]+d,1.35,stroke=0,fill=1)
        level=j
        for i,k in enumerate([0,1,0]):
            x=34+82*i
            dest=level if level not in (k,k+1) else 2*k+1-level
            p.lineTo(x,levels[level]+d)
            p.lineTo(x+62,levels[dest]+d)
            level=dest
        a=pi-(wire-1.5)*.30
        p.lineTo(276,levels[level]+d)
        p.lineTo(306+17*cos(a),levels[level]+17*sin(a))
        c.setLineWidth(.95)
        c.drawPath(p)
    y=levels[2-j]
    c.setFillColor(HexColor('#F3F6FA'))
    c.circle(306,y,17,stroke=1,fill=1)
    c.setFillColor(col)
    c.setFont('Times-Italic',12)
    c.drawCentredString(306,y-3,'D')
    c.setFont('Times-Roman',7)
    c.drawString(311,y-6,str(j+1))
    c.setFont('Helvetica',8)
    c.drawString(334,y-3,'bundle '+str(j+1))
c.showPage()
c.save()
