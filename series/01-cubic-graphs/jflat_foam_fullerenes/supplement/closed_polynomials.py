"""Exact polynomial check for Gemini 4 Neon, GPT 6.3 Astra and Igniz.

Use the audited paths, boundary colorings and Euler increments. No finite
field point, interpolation or matrix from the main verifier enters the sums.
With --compare, also compare every bit of the resulting full W4 block
with the main routine after computing the block.
"""
from collections import Counter
from contextlib import redirect_stdout
from functools import cache
from itertools import product
import json
from pathlib import Path
import sys
import audit_geometry as ag
from native_w4 import words

# Variables have ordinary degree 1 (paper degree 2). At any fixed
# homogeneous degree below STRIDE, X^a Y^b Z^c occupies bit a+STRIDE*b.
# Multiplication by Z changes the implicit degree and leaves the bit fixed.
L, STRIDE = 16, 64
assert 3*L < STRIDE

@cache
def cleared(a,b,c,h,i,j):
    assert h%2 == i%2 == j%2 == 0
    assert min(a,b,c)>=0
    degree = 2*(a+b+c)-h-i-j
    assert degree<=0
    p = 1 << (a+STRIDE*b)
    for u,v,k in ((STRIDE,0,h),(0,1,i),(1,STRIDE,j)):
        n = L-k//2
        assert n>=0
        while n:
            f = n & -n
            p = (p << (u*f)) ^ (p << (v*f))
            n -= f
    return degree,p

DEN = cleared(0,0,0,0,0,0)[1]
assert DEN and DEN.bit_count()==6

def recoder(g,cols):
    @cache
    def support(path):
        ag.trace_disks(g,path)
        data = []
        d = -2
        limits = []
        for op,r,x,cs in path:
            if op=='B':
                limits.append(2)
                d-=1
            if op=='Z': d+=1
            limits.extend(3 for _ in cs)
        for t,c in enumerate(cols):
            part=ag.signature(c,path)
            if part is None: continue
            h,slots=part
            assert -sum(h)==d and len(slots)==len(limits)
            data.append((t,h,slots))
        return d,limits,data
    def encode(path,dots):
        d,limits,data=support(path)
        assert all(0<=x<m for x,m in zip(dots,limits,strict=True))
        ans={}
        for idx,h,slots in data:
            a=[0,0,0]
            for q,p in zip(slots,dots,strict=True): a[q]+=p
            ans[idx]=(*a,*h)
        return d+2*sum(dots),ans
    return encode,support

def middle(A,hits,shift):
    result=[]
    for d,v in A:
        im={}
        for i,j,p in hits:
            if i not in v: continue
            m=[sum(c!=k for c in p) for k in range(3)]
            assert all(t in (0,2,4) for t in m)
            inc=[int(t!=0)-t//2 for t in m]
            assert -sum(inc)==shift and j not in im
            a,b,c,u,w,t=v[i]
            im[j]=(a,b,c,u+inc[0],w+inc[1],t+inc[2])
        result.append((d+shift,im))
    return result

def matrix(A,B,counts):
    rows=[]
    for d,s in A:
        row=0
        for index,(e,t) in enumerate(B):
            degree=d+e
            if degree>0 and degree%2==0:
                # Positive homogeneous polynomials have zero constant term.
                counts['skipped']+=1
                continue
            z=0
            for k in s.keys() & t.keys():
                a,b,c,h,i,j=s[k]
                x,y,w,r,u,v=t[k]
                check,term=cleared(a+x,b+y,c+w,h+r,i+u,j+v)
                assert degree==check
                z^=term
            if degree==0:
                assert z==0 or z==DEN
                counts['degree_zero']+=1
                if z:
                    row|=1<<index
                    counts['ones']+=1
            else:
                assert z==0
                counts['forced_zero']+=1
        rows.append(row)
    return rows

def selected(name,web,mark,C):
    W,ports=ag.corners(web,mark)
    cols=[ag.colors(g) for g in W]
    hits=ag.exterior(W,cols,mark,ports)
    V=[]
    for j,g in enumerate(W):
        encode,_=recoder(g,cols[j])
        basis=[encode(ag.norm(path),dots) for path,dots in C['paths'][j]]
        assert [d for d,v in basis]==C['degrees'][j]
        V.append(basis)
    stats=Counter()
    for j in range(4):
        B=matrix(V[j],V[j],stats)
        assert B==C['gram'][j],(name,j,'Gram')
        image=middle(V[j],hits[j],ag.SHIFTS[j])
        T=matrix(image,V[(j+1)%4],stats)
        assert T==C['transfer'][j],(name,j,'paired map')
    assert (stats['degree_zero'],stats['forced_zero'])==dict(
        W4=(18222,84356), **{'C30#2':(29602,146754)})[name]
    print(name,'selected closed pairings',dict(stats))

def block():
    encode,support=recoder(ag.W4,ag.colors(ag.W4))
    A,B=[],[]
    pathcount=0
    for path in words(ag.W4,True):
        pathcount+=1
        d,limits,_=support(path)
        for dots in product(*(range(m) for m in limits)):
            e=d+2*sum(dots)
            if e in (-1,1):
                (A if e==-1 else B).append(encode(path,dots))
    assert (pathcount,len(A),len(B))==(294,324,432)
    stats=Counter()
    P=matrix(A,B,stats)
    assert ag.rank(P)==19 and stats['degree_zero']==324*432
    print('W4 full degree (-1,1) block',dict(stats),'rank',ag.rank(P))
    return P

if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions')
    assert sys.argv[1:] in ([],['--compare'])
    C=json.loads(Path('closed_ranks.json').read_text())
    selected('W4',ag.W4,4,C['W4'])
    selected('C30#2',ag.c30(),15,C['C30#2'])
    P=block()
    if sys.argv[1:]:
        import verify_jflat_theorems as submitted
        with redirect_stdout(sys.stderr):
            _,other=submitted.verify_w4_enlargement_exhaustion()
        assert P==other
        print('All 139968 bits agree with the submitted W4 calculation.')
