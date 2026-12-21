"""Direct geometric pairing audit on W4 and C30#2.
Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.

Uses a rotation system, paths proposed by the independent enumerator,
and the checked disk construction. No engine or exported matrices are required.
For C30#2 only the original rotation is taken from the engine.
"""
from itertools import product
from collections import Counter
from pathlib import Path
import json
import native_w4 as n
from verify_w4_geometry import colors,geometry,sphere,smooth,terms,value,POINTS,mul,SHIFT

def proposals(g,first):
    for path in n.words(g,first):
        yield path

def sample(g,cols,first):
    def words():
        for path in proposals(g,first):
            b,slots,data=geometry(g,path,cols)
            for ds in product(*(range(m) for _,m in slots)):
                y,x=bytearray(len(cols)),bytearray(len(cols))
                for i,(p,h) in terms(data,ds):
                    y[i]=value(POINTS[1],h,p)
                    x[i]=value(POINTS[0],h,p)
                yield b+2*sum(ds),bytes(y),path,ds,bytes(x)
    w=sorted(words(),key=lambda z:z[0])
    seq=[w[i] for i in n.independent(z[1] for z in w)]
    print('T, number of words, selected, degree sum',len(cols),len(w),len(seq),sum(b[0] for b in seq))
    assert len(seq)==len(cols)
    return seq

def closed(source,target,shift):
    rows=[]
    for s in source:
        f=0
        for i,t in enumerate(target):
            # Only total degree zero can have a nonzero constant term.
            if s[0]+t[0]+shift: continue
            bits=[]
            for pos in (1,-1):
                bit=0
                for a,b in zip(s[pos],t[pos]):
                    if a and b: bit^=mul(a,b)
                bits.append(bit)
            assert bits[0]==bits[1] and bits[0] in (0,1)
            f|=bits[0]<<i
        rows.append(f)
    return rows

def corners(g,m):
    rest,(a,b,c,d)=n.cut(g,m)
    assert len({a,b,c,d})==4
    H=rest+((m,d,a),(m,b,c))
    k0,x=smooth(rest,[(a,b),(c,d)])
    k1,y=smooth(rest,[(a,d),(b,c)])
    assert not x and not y
    return (g,H,k0,k1),(a,b,c,d)

def transitions(cols,g,m,legs):
    a,b,c,d=legs
    outer=sorted({e for row in g for e in row}-{m,a,b,c,d})
    ports=(legs,legs,(min(a,b),)*2+(min(c,d),)*2,
           (min(a,d),min(b,c),min(b,c),min(a,d)))
    signatures={}
    for j,col in enumerate(cols):
        for i,r in enumerate(col):
            key=tuple(r[z] for z in ports[j]+tuple(outer))
            assert -1 not in key and j not in signatures.setdefault(key,{})
            signatures[key][j]=i
    hits=[[] for _ in range(4)]
    for key,ix in signatures.items():
        v=key[:4]
        t=tuple(a!=v[0] for a in v)
        j=((0,1,0,1),(0,0,1,1),(0,0,0,0),(0,1,1,0)).index(t)
        k=(j+1)%4
        assert set(ix)=={j,k} and len(set(v))<=2
        h=tuple(int(any(z!=q for z in v))-sum(z!=q for z in v)//2 for q in range(3))
        assert -sum(h)==SHIFT[j]
        hits[j].append((ix[j],ix[k],*(value(p,h,(0,0,0)) for p in POINTS)))
    return hits

def apply(record,triples,T,s):
    d,y,_,_,x=record
    u,v=bytearray(T),bytearray(T)
    for i,j,cx,cy in triples:
        u[j]=mul(y[i],cy)
        v[j]=mul(x[i],cx)
    return d+s,bytes(u),bytes(v)

def check(name,g,m,dims,ranks,poly):
    webs,legs=corners(g,m)
    print(name,'mark',m,'ports',legs)
    for w in webs: sphere(w)
    cols=[colors(w) for w in webs]
    assert [len(x) for x in cols]==dims
    A=[sample(w,c,j==0) for j,(w,c) in enumerate(zip(webs,cols))]
    B=[closed(h,h,0) for h in A]
    hits=transitions(cols,g,m,legs)
    C=[]
    for j in range(4):
        k=(j+1)%4
        im=[apply(z,hits[j],dims[k],SHIFT[j]) for z in A[j]]
        C.append(closed(im,A[k],0))
    data=[list(map(n.rank,P)) for P in (B,C)]
    print('specialized Gram and closed transfer ranks',data)
    assert data==ranks
    if data[0]==dims:
        # Invert the four constant Gram matrices and test the four composites.
        diffs=[]
        for j in range(4):
            piv,ker=n.eliminate(B[(j+1)%4])
            assert not ker
            diffs.append([n.solve(piv,f) for f in C[j]])
        for j in range(4):
            assert all(n.combine(diffs[j],w)==0 for w in diffs[j-1])
        print('All four compositions vanish in full Gram bases.')
    hh=[]
    for j in range(4):
        # Rank inside a fixed degree is computed by pairing with all tests.
        # In the W4 sample row, this measures homology only if A = M.
        row={}
        for d in sorted({r[0] for r in A[j]}):
            r=n.rank([c for c,z in zip(B[j],A[j]) if z[0]==d])
            o=n.rank([c for c,z in zip(C[j],A[j]) if z[0]==d])
            i=n.rank([c for c,z in zip(C[j-1],A[j-1]) if z[0]+SHIFT[j-1]==d])
            assert r>=o+i
            if r>o+i: row[d]=r-o-i
        hh.append(row)
    assert hh==poly
    print('homology by degree in the paired rows',hh)
    return dict(gram=B,transfer=C,degrees=[[z[0] for z in h] for h in A],
                paths=[[(r,ds) for _,_,r,ds,_ in h] for h in A])

def c30():
    g=[list(map(int,row.split())) for row in Path('C30_rotation.txt').read_text().splitlines()]
    assert len(g)==30 and all(i in g[j] for i,r in enumerate(g) for j in r)
    edges=[(i,j) for i,r in enumerate(g) for j in r if i<j]
    assert len(edges)==45 and edges[14]==(7,8)
    w=tuple(tuple(1+edges.index(tuple(sorted((i,j)))) for j in r) for i,r in enumerate(g))
    return w

if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions')
    a=check('W4',n.WEB,4,[180,168,72,84],[[178,168,72,84],[107,60,12,71]],
            [{},{-4:1},{},{4:1}])
    b=check('C30#2',c30(),15,[132,222,204,114],[[132,222,204,114],[78,142,58,54]],
            [{},{3:1,4:1},{-2:1,-1:1,0:1,1:1},{-4:1,-3:1}])
    with open('closed_ranks.json','x') as out:
        json.dump({'W4':a,'C30#2':b},out,separators=(',',':'))
        out.write('\n')
