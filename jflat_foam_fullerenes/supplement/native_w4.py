"""Independent W4 check. Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.

Python 3.10+ with assertions. No imports from the other calculation.
The rows below encode the graph from Boozer's public webpaper4, in its vertex
and edge labels e1..e42. All pairs are reconstructed from polygon weights.
See Section 5 for the proof and sources.
"""
from collections import Counter, defaultdict
from itertools import permutations, product
import json

WEB = (
    (1,2,3),(1,12,4),(4,13,5),(5,14,6),(2,6,7),(7,15,8),(8,16,9),
    (3,9,10),(10,17,11),(11,18,12),(19,30,37),(13,19,20),(20,38,21),
    (14,21,22),(22,39,23),(15,23,24),(24,40,25),(16,25,26),(26,41,27),
    (17,27,28),(28,42,29),(18,29,30),(31,37,36),(31,32,38),
    (32,33,39),(33,34,40),(34,35,41),(35,36,42))
MARK=4
COLORS=tuple(permutations(range(3)))
POINTS=((2,48,17),(1,59,58))
ROOT=(1,2,3)
# Logarithm and exponent table in F64 with generator z and z^6=z+1.
EXP=[1]
for _ in range(62):
    a=2*EXP[-1]
    EXP.append(a^67 if a>=64 else a)
LOG={x:i for i,x in enumerate(EXP)}
assert set(EXP)==set(range(1,64)) and EXP[21:43:21]==[59,58]
def multiply(a,b):
    return EXP[(LOG[a]+LOG[b])%63] if a and b else 0
MUL=tuple(bytes(multiply(i,j) if j<64 else 0 for j in range(256)) for i in range(64))

def edge_set(g):
    return set(e for r in g for e in r)

def faces(g):
    inc=defaultdict(list)
    for i,row in enumerate(g):
        for e in row:
            inc[e].append(i)
    assert all(len(x)==2 for x in inc.values())
    left={(i,e) for i,r in enumerate(g) for e in r}
    while left:
        start=i,e=min(left)
        vertices=[]
        rim=[]
        ext=[]
        while (i,e) in left:
            left.remove((i,e))
            row=g[i]
            j=row.index(e)
            vertices.append(i)
            ext.append(row[(j+1)%3])
            e=row[j-1]
            rim.append(e)
            i=sum(inc[e])-i
        assert (i,e)==start
        yield tuple(vertices),tuple(rim),tuple(ext)

def paint(g):
    # Build the 3-edge-colorings by assigning the most constrained vertex.
    color=[-1]*43
    def step(todo):
        if not todo:
            yield tuple(color)
            return
        v=max(todo,key=lambda v:sum(color[e]!=-1 for e in g[v]))
        row=g[v]
        fresh=[e for e in row if color[e]==-1]
        for trip in COLORS:
            if all(color[e] in (-1,t) for e,t in zip(row,trip)):
                for e,t in zip(row,trip):
                    color[e]=t
                yield from step(todo-{v})
                for e in fresh:
                    color[e]=-1
    return sorted(step(set(range(len(g)))))

def join(rest,pairs):
    # Retain the smallest label on a spliced strand, recording circles
    # when a connected group of ports has no end in the residual web.
    groups=[]
    for a,b in pairs:
        s={a,b}
        for h in list(groups):
            if h&s:
                groups.remove(h)
                s.update(h)
        groups.append(s)
    ids={a:min(h) for h in groups for a in h}
    graph=tuple(tuple(ids.get(e,e) for e in row) for row in rest)
    circles=tuple(min(h) for h in groups if min(h) not in edge_set(graph))
    return graph,circles

def cut(g,e):
    def ends(row):
        i=row.index(e)
        return row[(i+1)%3],row[i-1]
    (a,b),(c,d)=[ends(r) for r in g if e in r]
    rest=tuple(r for r in g if e not in r)
    return rest,(a,b,c,d)

def square():
    rest,(a,b,c,d)=cut(WEB,MARK)
    assert (a,b,c,d)==(1,12,13,5)
    h=rest+((MARK,d,a),(MARK,b,c))
    k0,r=join(rest,((a,b),(c,d)))
    k1,s=join(rest,((a,d),(b,c)))
    assert not r and not s
    return WEB,h,k0,k1

def branches(g,path=(),required=False):
    # (letter, ordered rim, exterior, closed circles). Reduce faces in
    # edge-label order. Only finished branches will be used as generators.
    if not g:
        yield path
        return
    if any(len(set(r))<3 for r in g):
        assert not required
        return
    vs,r,x=min(faces(g),key=lambda z:(len(z[1]),z[1]))
    n=len(r)
    if n>4:
        assert not required
        return
    assert 2<=n<=4 and len(set(vs))==n
    rest=tuple(row for i,row in enumerate(g) if i not in vs)
    if n==3:
        yield from branches(rest+(x,),path+(('T',r,x,()),),required)
    else:
        for j in range(2 if n==4 else 1):
            y=x[j:]+x[:j]
            new,cs=join(rest,zip(y[::2],y[1::2]))
            op=('S' if n==4 else 'B',r[j:]+r[:j],y,cs)
            yield from branches(new,path+(op,),required)

def words(g,initial):
    if not initial:
        yield from branches(g,required=True)
        return
    for e in sorted(edge_set(g)):
        rest,(a,b,c,d)=cut(g,e)
        new,cs=join(rest,((a,d),(b,c)))
        assert not cs
        yield from branches(new,(('Z',(e,),(a,d,b,c),()),),required=(e==MARK))

def recipe(path):
    # Add 4 - number of polygon sides to the facet label. No local
    # coordinate weight formulas and no local Euler recurrence are used.
    mass=Counter()
    equal=[]
    triangles=[]
    slots=[]
    for kind,r,x,cs in path:
        if kind=='T':
            triangles.append(x)
            mass.update(r)
            mass.subtract(x)
        else:
            for a,b in zip(x[::2],x[1::2]):
                equal.append((a,b))
                mass[a]-=2
            if kind=='S':
                equal.append((r[1],r[3]))
            for u in (r[::2] if kind=='S' else r):
                mass[u]+=2
            if kind=='B':
                slots.append((r[0],2))
        for u in cs:
            mass[u]+=4
            slots.append((u,3))
    assert sum(mass.values())%2==0
    return mass,equal,triangles,slots

def records(g,cols,initial):
    for path in words(g,initial):
        mass,equal,triangles,slots=recipe(path)
        base=-sum(mass.values())//2
        profiles=[]
        for i,c in enumerate(cols):
            if any(c[x]!=c[y] for x,y in equal) or any(len({c[e] for e in t})<3 for t in triangles):
                continue
            net=[0]*3
            for e,w in mass.items():
                net[c[e]]+=w
            # Four times the Euler characteristic of the open two-color
            # surface, computed by doubling across its boundary circles.
            w=tuple(sum(net)-v for v in net)
            assert all(a%4==0 for a in w) and sum(w)==-4*base
            profiles.append((i,w,tuple(c[u] for u,_ in slots)))
        for ds in product(*(range(n) for u,n in slots)):
            deg=base+2*sum(ds)
            label=(path,ds)
            vec=[bytearray(len(cols)) for _ in POINTS]
            for i,w,t in profiles:
                for v,x in zip(vec,POINTS):
                    exp=sum(d*LOG[x[k]] for d,k in zip(ds,t))
                    exp-=8*sum(w[k]*LOG[x[k-2]^x[k-1]] for k in range(3))
                    v[i]=EXP[exp%63]
            yield deg,label,bytes(vec[0]),bytes(vec[1])

def dot(a,b):
    return sumxor(MUL[x][y] for x,y in zip(a,b) if x and y)
def sumxor(seq):
    a=0
    for s in seq:
        a^=s
    return a

def independent(vectors):
    piv={}
    for i,v in enumerate(vectors):
        w=bytearray(v)
        for j,k in enumerate(w):
            if not k:
                continue
            if j not in piv:
                piv[j]=w.translate(MUL[EXP[-LOG[k]%63]])
                yield i
                break
            z=piv[j].translate(MUL[k])
            w[:]=bytes(x^y for x,y in zip(w,z))

def basis(vecs):
    return [vecs[i] for i in independent(vecs)]

def support(v):
    while v:
        b=v&-v
        yield b.bit_length()-1
        v^=b

def combine(A,c):
    return sumxor(A[i] for i in support(c))

def eliminate(A):
    piv={}
    ker=[]
    for j,v in enumerate(A):
        c=1<<j
        while v:
            k=v.bit_length()-1
            if k not in piv:
                piv[k]=(v,c)
                break
            u,b=piv[k]
            v^=u
            c^=b
        if not v:
            ker.append(c)
    return piv,ker

def rank(A):
    return len(eliminate(A)[0])

def solve(piv,v):
    c=0
    while v:
        u,b=piv[v.bit_length()-1]
        v^=u
        c^=b
    return c

def lin(vectors,c):
    return sumxor(int.from_bytes(vectors[i],'little') for i in support(c)).to_bytes(len(vectors[0]),'little')

def mask(deg,d):
    return sum(1<<i for i,a in enumerate(deg) if a==d)

def binary(a):
    assert set(a)<={0,1}
    return sum(v<<i for i,v in enumerate(a))

def pairing(a,b):
    return [binary([dot(v,w) for w in b]) for v in a]

def restrict(A,src,tgt,shift):
    # Each nonzero homogeneous coefficient over F2[E] is a monomial.
    assert len(A)==len(src)
    for v,d in zip(A,src):
        assert all(d+shift>=tgt[j] and (d+shift-tgt[j])%6==0 for j in support(v))
    return [v&mask(tgt,d+shift) for v,d in zip(A,src)]

def gram0(G,deg):
    return restrict(G,deg,[-d for d in deg],0)

def ports(c,j):
    a,b,h,d=1,12,13,5
    ids=((a,b,h,d),(a,b,h,d),(a,a,d,d),(a,b,b,a))[j]
    ext=tuple(c[x] for x in ids)
    outside=tuple(c[e] for e in range(1,43) if e not in (a,b,h,d,MARK))
    assert min(ext+outside)>=0
    return ext,outside

def match(cols,j):
    # Close a generator, the local cobordism and a reflected target test.
    # Each exterior coloring shared by the source and target has one local
    # extension. Count only the extra 4-n weights of this middle piece.
    left={ports(c,j):i for i,c in enumerate(cols[j])}
    k=(j+1)%4
    right={ports(c,k):i for i,c in enumerate(cols[k])}
    assert len(left)==len(cols[j]) and len(right)==len(cols[k])
    trans=[]
    for sig in sorted(left.keys() & right.keys()):
        x=sig[0]
        a=x[0]
        if j==2:
            assert len(set(x))==1
            mass={a:-4}
        else:
            assert len(set(x))==2
            b,=set(x)-{a}
            h=3-a-b
            assert x==((a,b,a,b),(a,a,b,b),None,(a,b,b,a))[j]
            mass={a:-2,b:-2,h:2}
        weights=[]
        for p in POINTS:
            exp=-8*sum(sum(w for c,w in mass.items() if c!=i)*LOG[p[i-1]^p[i-2]]
                       for i in range(3))
            weights.append(EXP[exp%63])
        trans.append((left[sig],right[sig],*weights))
    return trans

def move(row,terms,n,k):
    v=bytearray(n)
    for item in terms:
        i,j=item[:2]
        v[j]=MUL[row[i]][item[2+k]]
    return bytes(v)

def blocks(degs,vectors,cols):
    gram=[pairing(b,b) for b in vectors[1]]
    assert all(rank(g)==len(g) for g in gram)
    maps=[]
    for j in range(4):
        k=(j+1)%4
        trans=match(cols,j)
        P=[]
        for t in (0,1):
            P.append([move(v,trans,len(cols[k]),t) for v in vectors[t][j]])
        # Compute actual pairings first. Verify all degree-zero constants
        # agree at both points, and all negative/odd pairings vanish.
        lhs=pairing(P[1],vectors[1][k])
        for u,row,d in zip(P[0],lhs,degs[j]):
            for i,(v,e) in enumerate(zip(vectors[0][k],degs[k])):
                total=d+e+SHIFT[j]
                if total<=0 or total%2:
                    assert dot(u,v)==((row>>i)&1)
                    assert total==0 or not (row>>i)&1
        piv,_=eliminate(gram[k])
        C=[solve(piv,p) for p in lhs]
        assert all(lin(vectors[1][k],v)==w for v,w in zip(C,P[1]))
        assert rank(C)==len(trans)
        maps.append(C)
    return gram,maps

SHIFT=(1,1,2,1)

def analyze(degs,gram,maps,paired=False):
    n=[len(d) for d in degs]
    g0=[gram0(g,d) for g,d in zip(gram,degs)]
    assert all(rank(g)==len(g) for g in g0[1:])
    out=[restrict(A,degs[j],degs[(j+1)%4],SHIFT[j]) for j,A in enumerate(maps)]
    for A in (maps,out):
        for j in range(4):
            assert all(combine(A[j],v)==0 for v in A[j-1])
    rad=eliminate(g0[0])[1]
    assert all(combine(out[0],r)==0 for r in rad)
    if paired:
        # Measuring the image at L0 modulo the pairing radical amounts
        # to applying the specialized Gram matrix to its columns.
        out[3]=[combine(g0[0],v) for v in out[3]]
        n[0]-=len(rad)
    ranks=list(map(rank,out))
    h=[n[j]-ranks[j]-ranks[j-1] for j in range(4)]
    hd=[]
    for j,D in enumerate(degs):
        hist={}
        for a in sorted(set(D)):
            count=D.count(a)
            if paired and j==0:
                count-=sum(bool(r&mask(D,a)) for r in rad)
            outgoing=rank([x for x,d in zip(out[j],D) if d==a])
            incoming=rank([x for x,d in zip(out[j-1],degs[j-1]) if d+SHIFT[j-1]==a])
            assert count>=incoming+outgoing
            if count>incoming+outgoing:
                hist[a]=count-incoming-outgoing
        assert sum(hist.values())==h[j]
        hd.append(hist)
    return dict(dim=n,ranks=ranks,homology=h,graded=hd)

def check_points(records0):
    ans=[]
    for i in (2,3):
        def choose(cond):
            return basis([r[i] for r in records0 if cond(r[0])])
        ev=choose(lambda d:d%2==0 and d<=6)
        lo=choose(lambda d:d==-3)
        neg=choose(lambda d:d<0 and d%2)
        pos=choose(lambda d:d==1)
        assert len(ev)==len(basis([bytes(dot(x,y) for y in ev) for x in ev]))==120
        assert all(not dot(x,y) for x in neg for y in ev+neg)
        assert all(not dot(x,y) for x in lo for y in pos)
        ans.append([len(ev),len(lo),len(neg),len(pos)])
    assert ans==[[120,10,30,49],[120,10,29,20]]
    aa,bb=[[r for r in records0 if r[0]==d] for d in (-1,1)]
    def matrix(i):
        return pairing([r[i] for r in aa],[r[i] for r in bb])
    P=matrix(2)
    assert P==matrix(3) and rank(P)==19
    print('two-point dimensions',ans,'full constant pairing',len(aa),len(bb),'rank',rank(P))
    return ans

def main():
    webs=square()
    cols=[paint(g) for g in webs]
    assert [len(c) for c in cols]==[180,168,72,84]
    samples=[sorted(records(g,c,j==0),key=lambda r:r[0]) for j,(g,c) in enumerate(zip(webs,cols))]
    count=Counter(r[0] for r in samples[0])
    print('L0 word histogram',sorted(count.items()))
    assert sum(count.values())==4248 and count[8]==6
    check_points(samples[0])
    chosen=[[A[i] for i in independent(r[3] for r in A)] for A in samples]
    degs=[[r[0] for r in a] for a in chosen]
    assert list(map(len,chosen))==list(map(len,cols))
    assert list(map(sum,degs))==[6,0,0,0]
    vectors=[[[r[t] for r in a] for a in chosen] for t in (2,3)]
    Y=vectors[1][0]
    G=pairing(Y,Y)
    G0=gram0(G,degs[0])
    ker=eliminate(G0)[1]
    assert rank(G)==180 and rank(G0)==178
    pivot={}
    for c in ker:
        d,={degs[0][i] for i in support(c)}
        p=max(support(c))
        pivot[d]=p
        print('radical',d,'at',p,'support',list(support(c)))
        for vec in vectors:
            vec[0][p]=lin(vec[0],c)
    assert set(pivot)=={1,5}
    gram,maps=blocks(degs,vectors,cols)
    # Search directly in the raw degree-one radical lift at y. Three
    # extensions to one regular foam would have evenly many common stars.
    assert pivot=={1:127,5:178} and gram[0][127]==1<<178
    assert [i for i,d in enumerate(degs[0]) if d>=5 and (d-5)%6==0]==[178]
    forced=[i for i,x in enumerate(vectors[1][0][127]) if x]
    assert len(forced)==54
    from itertools import combinations
    def stars(ids):
        u,v,w=(cols[0][i] for i in ids)
        return [j for j,row in enumerate(WEB,1) if all(u[e]==v[e]==w[e] for e in row)]
    ids=next(t for t in combinations(forced,3) if stars(t)==[1])
    assert ids==(0,6,18)
    print('degree -5 obstruction, forced colorings',ids,'common star',stars(ids))
    obstruction=dict(indices=ids,vertices=stars(ids),support=forced,
                     colors=[''.join(map(str,cols[0][i][1:])) for i in ids])
    assert list(map(rank,maps))==[108,60,12,72]
    print('generic ranks',list(map(rank,maps)))
    assert all(sum(ds)==0 for ds in degs[1:])
    result=dict(raw=analyze(degs,gram,maps),paired=analyze(degs,gram,maps,True))
    for d,p in pivot.items():
        ds=[a[:] for a in degs]
        ds[0][p]-=6
        assert sum(ds[0])==0 and rank(gram0(gram[0],ds[0]))==180
        result['divide'+str(d)]=analyze(ds,gram,maps,True)
    assert result['raw']['ranks']==[107,60,12,72]
    assert result['paired']['ranks']==[107,60,12,71]
    assert result['divide1']['ranks']==[108,60,12,72]
    assert result['divide5']['ranks']==[107,60,12,71]
    assert result['paired']['graded']==[{}, {-4:1}, {}, {4:1}]
    assert result['divide1']['graded']==[{}, {}, {}, {}]
    for key,value in result.items():
        print(key,value)
    gz=gram0(gram[0],degs[0])
    enter=restrict(maps[3],degs[3],degs[0],1)
    leave=restrict(maps[0],degs[0],degs[1],1)
    deg0=[i for i,d in enumerate(degs[3]) if d==0]
    assert len(deg0)==4
    images=[enter[i] for i in deg0]
    paircols=[combine(gz,w) for w in images]
    assert rank(paircols)==4
    rowids=list(independent(bytes((v>>i)&1 for v in paircols) for i in range(180)))
    minor=[[v>>i&1 for v in paircols] for i in rowids]
    assert len(rowids)==4 and all(degs[0][i]==-1 for i in rowids)
    assert [d for i,d in enumerate(degs[3]) if enter[i]==1<<pivot[5]]==[4]
    one=[i for i,d in enumerate(degs[0]) if d==1]
    assert [rank([a[i] for i in one]) for a in (maps[0],leave)]==[16,15]
    assert rank(images+[1<<pivot[1]])==5
    assert not leave[pivot[1]] and maps[0][pivot[1]]
    assert all(degs[1][i]==-4 for i in support(maps[0][pivot[1]]))
    assert all(not combine(maps[0],v) for v in images)
    print('K1 degree zero',deg0,'L0 test IDs',rowids,'minor',minor)
    print('d0 of radical lift in degree 1, after E division',list(support(maps[0][pivot[1]])))
    # Zero-based indices refer to the native degree-sorted bases after the
    # two radical replacements. The field vectors here are at y only.
    cert=dict(degrees=degs,gram=gram,maps=maps,radical=pivot,relations=ker,
              basis_ids=[[i for i in independent(r[3] for r in a)] for a in samples],
              columns=[[v.hex() for v in a] for a in vectors[1]],cases=result,
              obstruction=obstruction,
              minor=dict(sources=deg0,tests=rowids,entries=minor),
              words=dict(sources=[chosen[3][i][1] for i in deg0],
                         tests=[chosen[0][i][1] for i in rowids]))
    with open('native_w4.json','x') as out:
        json.dump(cert,out,separators=(',',':'))
        out.write('\n')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    main()
