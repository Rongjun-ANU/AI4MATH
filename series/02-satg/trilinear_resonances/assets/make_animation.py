"""Animate the frequency sets and energies of the second worked example.
KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz · 23 December 2026
Usage: python3 assets/make_animation.py EXISTING_OUTPUT_DIRECTORY
Requires Pillow 13.0.0 with its default font. Neither Lean nor the guides run this file.
"""
from cmath import exp, pi
from math import cos, sin, isclose
from pathlib import Path
import sys
from PIL import Image, ImageDraw, ImageFont

I = range(6,11)
F = range(1,11)
w = {pow(2,t,11):exp(-2j*pi*t/10) for t in range(10)}
B = {y:sum(w[m]*w[k]*exp(2j*pi*(m*k*y%11)/11) for m in I for k in I) for y in F}
def selected(h):
    return {h*n%11 for n in I}
energy = [sum(abs(B[y])**2 for y in selected(h)) for h in F]
assert isclose(sum(energy),4155,abs_tol=1e-7)
navy,white,muted,dim,aqua,gold = '#102734','#f7f4e8','#9ab6bc','#365362','#65e0c5','#ffd180'
def draw(h):
    im=Image.new('RGB',(1080,414),navy)
    d=ImageDraw.Draw(im)
    def label(x,y,s,size=24,col=white,anchor='mm'):
        d.text((x,y),s,font=ImageFont.load_default(size=size),anchor=anchor,fill=col)
    label(200,37,'hI    (mod 11)',26)
    label(435,37,'E(h)',26,white,'lm')
    label(1001,37,'h = %d      E(h) = %.2f' % (h,energy[h-1]),26,aqua,'rm')
    d.line((393,26,393,382),fill=dim,width=2)
    d.ellipse((70,100,330,360),outline=dim,width=3)
    label(200,229,'h = %d'%h,32)
    for y in F:
        angle=2*pi*(y-1)/10-pi/2
        x,v=200+130*cos(angle),230+130*sin(angle)
        active=y in selected(h)
        d.ellipse((x-25,v-25,x+25,v+25),fill=aqua if active else dim)
        label(x,v,y.__str__(),24,navy if active else white)
    def level(value):
        return 335-round(value*0.39)
    d.line((437,336,1001,336),fill=muted,width=2)
    for j,e in enumerate(energy,1):
        x=465+(j-1)*56
        d.rounded_rectangle((x-17,level(e),x+17,334),6,fill=aqua if j==h else dim)
        label(x,366,str(j),22,aqua if j==h else muted)
    label(1030,366,'h',22)
    y=level(415.5)
    for x in range(437,1001,15):
        d.line((x,y,x+7,y),fill=gold,width=2)
    label(1011,y-20,'415.5',19,gold,'lm')
    return im
if __name__=='__main__':
    out=Path(sys.argv[1])
    frames=[draw(h) for h in F]
    frames[0].save(out/'windows.png')
    frames[0].save(out/'windows.gif',save_all=True,append_images=frames[1:],
                   duration=1200,loop=0,disposal=2,optimize=False)
