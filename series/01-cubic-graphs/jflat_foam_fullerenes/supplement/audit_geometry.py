"""Geometric checks by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
From paths to pairings using dual vertex colorings and small fields.
Reads closed_ranks.json, native_w4.json and C30_rotation.txt.
--compare also observes the main verifier via sys.setprofile.
No results from the main verifier are used to calculate the new matrices.
"""
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from itertools import product
from pathlib import Path
from functools import lru_cache
from math import prod
import json
import sys

W4 = ((1,2,3),(1,12,4),(4,13,5),(5,14,6),(2,6,7),(7,15,8),(8,16,9),
      (3,9,10),(10,17,11),(11,18,12),(19,30,37),(13,19,20),(20,38,21),
      (14,21,22),(22,39,23),(15,23,24),(24,40,25),(16,25,26),(26,41,27),
      (17,27,28),(28,42,29),(18,29,30),(31,37,36),(31,32,38),
      (32,33,39),(33,34,40),(34,35,41),(35,36,42))
SHIFTS = 1,1,2,1

def c30():
    R = [list(map(int,l.split())) for l in Path('C30_rotation.txt').read_text().splitlines()]
    edges = [(i,j) for i,r in enumerate(R) for j in r if i<j]
    assert len(R)==30 and len(edges)==45 and edges[14]==(7,8)
    return tuple(tuple(edges.index(tuple(sorted([i,j])))+1 for j in r) for i,r in enumerate(R))

def corners(web,mark):
    ends = [r for r in web if mark in r]
    remain = tuple(r for r in web if mark not in r)
    (a,b),(c,d) = [(r[(r.index(mark)+1)%3], r[r.index(mark)-1]) for r in ends]
    def join(changes):
        return tuple(tuple(changes.get(e,e) for e in r) for r in remain)
    assert (a,b,c,d) in ((1,12,13,5),(2,14,16,17))
    return (web,remain+((mark,d,a),(mark,b,c)),
            join({b:a, max(c,d):min(c,d)}),join({d:a,c:b})),(a,b,c,d)

@lru_cache(None)
def dual(g):
    # Each oriented edge is the outgoing dart at v. Turn via the
    # predecessor at its far end. The orbits are the dual vertices.
    at=defaultdict(list)
    for v,r in enumerate(g):
        assert len(set(r))==len(r)==3
        for e in r: at[e].append(v)
    assert all(len(vs)==2 for vs in at.values())
    def other(e,v):
        i,j=at[e]
        assert v in at[e]
        return i^j^v
    seen={0}
    stack=[0]
    while stack:
        i=stack.pop()
        for e in g[i]:
            j=other(e,i)
            if j not in seen:
                stack.append(j)
                seen.add(j)
    assert len(seen)==len(g)
    face={}
    cycles=[]
    for v,r in enumerate(g):
        for e in r:
            if (v,e) in face: continue
            cur=(v,e)
            rim=[]
            while cur not in face:
                face[cur]=len(cycles)
                i,b=cur
                rim.append(b)
                j=other(b,i)
                cur=(j,g[j][g[j].index(b)-1])
            assert cur==(v,e)
            cycles.append(tuple(rim))
    assert len(g)+len(cycles)==len(at)+2
    return {e:(face[i,e],face[j,e]) for e,(i,j) in at.items()},cycles

def colors(g):
    ends,cycles=dual(g)
    adj=[set() for _ in cycles]
    for i,j in ends.values():
        assert i!=j
        adj[i].add(j)
        adj[j].add(i)
    # A Z2 x Z2 potential is unique up to a constant on the sphere.
    assignments={0:0}
    ans=[]
    def fill():
        if len(assignments)==len(adj):
            c=[-1]*(1+max(ends))
            for e,(i,j) in ends.items(): c[e]=(assignments[i]^assignments[j])-1
            assert all({c[e] for e in r}=={0,1,2} for r in g)
            ans.append(tuple(c))
            return
        u=max(set(range(len(adj)))-assignments.keys(),
              key=lambda v:(len(adj[v]&assignments.keys()),len(adj[v])))
        for a in set(range(4))-{assignments[v] for v in adj[u] if v in assignments}:
            assignments[u]=a
            fill()
            del assignments[u]
    fill()
    assert len(set(ans))==len(ans)
    return sorted(ans)

def trace_disks(g,path):
    for pos,(m,r,x,cs) in enumerate(path):
        edges,cycles=dual(g)
        assert len(r)==len(set(r))==dict(B=2,T=3,S=4,Z=1)[m]
        assert set(x).isdisjoint(r)
        if m=='Z':
            assert pos==0 and len(x)==4
            vertices=[(r[0],x[0],x[2]),(r[0],x[3],x[1])]
        else:
            assert any(r==q[k:]+q[:k] for q in cycles for k in range(len(q)))
            vertices=[(r[i-1],e,r[i]) for i,e in enumerate(x)]
        rest=list(g)
        for v in vertices:
            match=next(t for t in rest if v in (t,t[1:]+t[:1],t[2:]+t[:2]))
            rest.remove(match)
        assert set(r)<=edges.keys() and all(set(r).isdisjoint(t) for t in rest)
        if m=='T':
            assert len(set(x))==3 and not cs
            g=tuple(rest)+(x,)
        else:
            # Glue matching arcs, including a possible repeated external label.
            groups=[{e} for e in set(x)]
            for i in range(0,len(x),2):
                u,v=x[i:i+2]
                joined=set().union(*(s for s in groups if u in s or v in s))
                groups=[s for s in groups if s.isdisjoint(joined)]+[joined]
            rename={e:min(s) for s in groups for e in s}
            g=tuple(tuple(rename.get(e,e) for e in t) for t in rest)
            loose=set(rename.values())-{e for t in g for e in t}
            assert set(cs)==loose
            assert (not g)==(len(cs)==1)==(pos+1==len(path))
            assert not g or not cs
    assert not g and len(path[-1][3])==1

def signature(c,path):
    # Entry k is the Euler increment for the two colors OTHER than k.
    h=[0,0,0]
    slots=[]
    for m,r,x,cs in path:
        a=c[x[0]]
        if m=='T':
            if {c[e] for e in x}!={0,1,2}: return
        elif m=='B':
            if a!=c[x[1]]: return
            h[a]+=1
            slots.append(c[r[0]])
        else:
            b=c[x[2]]
            if a!=c[x[1]] or b!=c[x[3]]: return
            if m=='Z':
                assert a!=b and c[r[0]]==3-a-b
                h[3-a-b]-=1
            else:
                if c[r[1]]!=c[r[3]]: return
                if a==b:
                    assert c[r[0]]==c[r[2]]
                    h[a]+=1
                    h[c[r[0]]]-=1
                else:
                    assert {c[r[0]],c[r[1]],c[r[2]]}=={0,1,2}
        for e in cs:
            for k in range(3): h[k]+=int(c[e]!=k)
            slots.append(c[e])
    return tuple(h),tuple(slots)

def xor(items):
    ans=0
    for x in items: ans^=x
    return ans

def apply(A,vector):
    return xor(c for i,c in enumerate(A) if vector>>i&1)

def solve(A,B):
    # Reduce a full set of equations by ascending pivots. B may
    # consist of several right hand sides. Check the residuals.
    rows=[v | (1<<(k+len(A))) for k,v in enumerate(A)]
    n=len(A)
    for i in range(n):
        p=next(j for j in range(i,n) if rows[j]>>i&1)
        rows[p],rows[i]=rows[i],rows[p]
        for j in range(n):
            if i!=j and rows[j]>>i&1: rows[j]^=rows[i]
    inv=[v>>n for v in rows]
    result=[apply(inv,v) for v in B]
    assert [apply(A,v) for v in result]==B
    return result

def rank(A):
    w=list(A)
    k=0
    while w:
        p=w.pop()
        if p:
            b=p&-p
            w=[v^p if v&b else v for v in w]
            k+=1
    return k

class Field:
    def __init__(self,roots,poly):
        self.r=roots
        q=1<<(poly.bit_length()-1)
        def times(a,b):
            v=0
            while b:
                if b&1: v^=a
                b>>=1
                a<<=1
                if a>=q: a^=poly
            return v
        self.mul=[[times(a,b) for b in range(q)] for a in range(q)]
        self.terms={}
        for e in range(1,q):
            assert set(self.mul[e])==set(range(q))
            self.terms[e]=[1]
            for _ in range(q-2):
                self.terms[e].append(times(self.terms[e][-1],e))
        self.q=q
    def pow(self,v,p):
        return self.terms[v][p%(self.q-1)]
    def value(self,h,slots,dots):
        # Invert squaring by the (q/2)-th power.
        w=1
        for k,e in enumerate(h):
            w=self.mul[w][self.pow(self.r[k-1]^self.r[k-2],-e*(self.q//2))]
        for k,p in zip(slots,dots): w=self.mul[w][self.pow(self.r[k],p)]
        return w
    def middle(self,p):
        # A two-color crossing/zip contributes the square root of
        # their sum. A saddle contributes the product for both pairs.
        a=p[0]
        factors=(set(p)-{a}) or (set(range(3))-{a})
        return self.pow(xor(self.r[z] for z in set(p)),self.q//2) if len(factors)==1 else self.pow(
            self.mul[self.r[a]^self.r[(a+1)%3]][self.r[a]^self.r[(a+2)%3]],self.q//2)
    def pairing(self,A,B,db,dc,shift,unit,stats):
        rows=[]
        for v,d in zip(A,db):
            row=0
            s=[(i,self.mul[a]) for i,a in enumerate(v) if a]
            for j,(w,f) in enumerate(zip(B,dc)):
                z=d+f+shift
                t=xor(T[w[i]] for i,T in s)
                if z<0 or z%2:
                    assert t==0
                    stats['forced zero']+=1
                if unit:
                    assert t in (0,1) and (not t or (z>=0 and z%6==0))
                elif z==0:
                    assert t in (0,1)
                    stats['constant']+=1
                else:
                    continue
                row|=t<<j
            rows.append(row)
        return rows

def exterior(W,cs,mark,legs):
    # Compare the colors of every stub in the unchanged vertices.
    # Corner order is fixed independently of the port pattern.
    base=[r for r in W[0] if mark not in r]
    sigs=defaultdict(dict)
    for j,(g,C) in enumerate(zip(W,cs)):
        fixed=[r for r in g if mark not in r] if j==0 else list(g[:len(base)])
        flat=[e for r in fixed for e in r]
        for i,c in enumerate(C):
            key=tuple(c[e] for e in flat)
            assert min(key)>=0 and j not in sigs[key]
            sigs[key][j]=i
    hits=[[] for _ in W]
    for k,rows in sigs.items():
        j,=[s for s in rows if (s+1)%4 in rows]
        assert len(rows)==2
        old=[e for r in base for e in r]
        a,b,c,d=p=tuple(k[old.index(e)] for e in legs)
        assert [a==c and b==d and a!=b,a==b and c==d and a!=c,
                a==b==c==d,a==d and b==c and a!=b][j]
        hits[j].append((rows[j],rows[(j+1)%4],p))
    return hits

def norm(path):
    return tuple((op,tuple(r),tuple(x),tuple(cs)) for op,r,x,cs in path)

def observe():
    import verify_jflat_theorems as sub
    evidence={}
    paths=defaultdict(dict)
    def hook(f,event,result):
        if event!='return': return
        if f.f_code.co_name=='geom_eval':
            a=f.f_locals
            g=a['g']
            key=norm(a['path'])
            assert key not in paths[g]
            paths[g][key]=result
        if f.f_code.co_name=='run_direct':
            a=f.f_locals
            evidence[a['name']]=([paths[w] for w in a['webs']],a['B'],a['C'],a['cols'],
                                  [[v[0] for v in basis] for basis in a['A']])
        if f.f_code.co_name=='verify_w4_enlargement_exhaustion':
            a=f.f_locals
            evidence['unit']=(a['gram'],a['maps'],a['degs'])
    previous=sys.getprofile()
    sys.setprofile(hook)
    try:
        # Mirror the current verifier, including the sample cross-check.
        # Keep its progress messages separate from this audit's numeric record.
        with redirect_stdout(sys.stderr):
            sub.verify_c30_and_w4_direct_geometry(sub.verify_w4_enlargement_exhaustion())
    finally:
        sys.setprofile(previous)
    assert set(evidence)=={'W4','C30#2','unit'}
    return evidence

def field_basis(F,rows):
    piv={}
    for v in rows:
        for k in range(len(v)):
            a=v[k]
            if not a: continue
            if k not in piv:
                piv[k]=[F.mul[F.pow(a,-1)][z] for z in v]
                break
            m=F.mul[a]
            v=[x^m[z] for x,z in zip(v,piv[k])]
    return list(piv.values())

def test_bound(F,tab,unit):
    # Run the arbitrary-tester argument on the very same paths as the
    # direct certificate. The points are different from both submitted points.
    vectors=defaultdict(list)
    for d,slots,data in tab.values():
        for dots in product(*(range(m) for _,m in slots)):
            v=[0]*180
            for i,h,sc in data:
                v[i]=F.value(h,sc,dots)
            vectors[d+2*sum(dots)].append(v)
    assert sum(map(len,vectors.values()))==4248 and len(vectors[8])==6
    assert (len(vectors[-1]),len(vectors[1]))==(324,432)
    even=field_basis(F,[v for d,A in vectors.items() if d%2==0 for v in A])
    N=field_basis(F,vectors[-3]+vectors[-1])
    U=field_basis(F,vectors[-3])
    gram=[[xor(F.mul[x][y] for x,y in zip(v,w)) for v in even] for w in even]
    dims=(len(even),len(field_basis(F,gram)),len(N),len(U))
    assert dims==(120,120,29 if unit else 30,10)
    M=F.pairing(vectors[-1],vectors[1],[-1]*324,[1]*432,0,unit,Counter())
    assert rank(M)==19
    print(' GF',F.q,'W4 even, restricted form, negative odd, -3',dims,'324x432 rank',rank(M))
    return M

def check(name,web,mark,C,native,ev):
    W,legs=corners(web,mark)
    cs=[colors(g) for g in W]
    D=C['degrees']
    assert list(map(len,D))==list(map(len,cs))
    hits=exterior(W,cs,mark,legs)
    print(name,'ports',legs,'Tait',list(map(len,cs)),'middle',list(map(len,hits)))
    if ev:
        proposed,b,t,old,ds=ev[name]
        assert (b,t,old,ds)==(C['gram'],C['transfer'],cs,D)
        if name=='W4':
            assert ev['unit']==(native['gram'],native['maps'],native['degrees'])
    tables=[]
    for j,g in enumerate(W):
        selected={norm(p) for p,_ in C['paths'][j]}
        allpaths=proposed[j] if ev else dict.fromkeys(selected)
        assert selected<=allpaths.keys()
        tab={}
        count=steps=0
        types=Counter()
        for path in allpaths:
            trace_disks(g,path)
            steps+=len(path)
            slots=[]
            for m,r,x,extra in path:
                types[m]+=1
                if m=='B': slots.append((r[0],2))
                slots.extend((e,3) for e in extra)
            count+=prod(m for _,m in slots)
            d=-2+sum((1 if m=='Z' else -1 if m=='B' else 0) for m,*_ in path)
            data=[]
            for i,c in enumerate(cs[j]):
                item=signature(c,path)
                if item is None: continue
                h,dotcols=item
                assert d==-sum(h) and len(dotcols)==len(slots)
                data.append((i,h,dotcols))
            if ev:
                b,sl,old=allpaths[path]
                assert (sl,old)==(slots,data) and (b==d or not data)
            tab[path]=d,slots,data
        print(' ',j,len(tab),'paths',count,'dotted words',steps,'patches',dict(types))
        tables.append(tab)
    for unit,F in [(False,Field((1,2,4),0b1011)),(True,Field((1,2,3),0b111))]:
        if name=='W4' and ev:
            block=test_bound(F,tables[0],unit)
            if unit: assert block==first_block
            else: first_block=block
        V=[]
        for j,paths in enumerate(C['paths']):
            basis=[]
            for (raw,dots),deg in zip(paths,D[j],strict=True):
                base,slots,data=tables[j][norm(raw)]
                assert len(dots)==len(slots) and all(0<=d<m for d,(_,m) in zip(dots,slots))
                assert base+2*sum(dots)==deg
                v=[0]*len(cs[j])
                for i,h,colors_ in data:
                    v[i]=F.value(h,colors_,dots)
                basis.append(v)
            V.append(basis)
        if unit and name=='W4':
            for r in native['relations']:
                k=r.bit_length()-1
                assert apply(C['gram'][0],r)==0
                V[0][k]=[apply(col,r) for col in zip(*V[0])]
        B,T=[],[]
        stats=Counter()
        for j in range(4):
            k=(j+1)%4
            B.append(F.pairing(V[j],V[j],D[j],D[j],0,unit,stats))
            im=[]
            for v in V[j]:
                z=[0]*len(D[k])
                for i,l,p in hits[j]: z[l]^=F.mul[v[i]][F.middle(p)]
                im.append(z)
            T.append(F.pairing(im,V[k],D[j],D[k],SHIFTS[j],unit,stats))
        ranks=list(map(rank,B))
        ts=list(map(rank,T))
        print(' GF',F.q,'Gram',ranks,'maps',ts,dict(stats))
        if not unit:
            assert (B,T)==(C['gram'],C['transfer'])
        if unit or name=='C30#2':
            assert ranks==list(map(len,D))
            A=[solve(B[(j+1)%4],T[j]) for j in range(4)]
            assert all(apply(A[j],v)==0 for j in range(4) for v in A[j-1])
            if unit:
                assert ts==list(map(len,hits))
                if name=='W4':
                    assert B==native['gram'] and A==native['maps'] and D==native['degrees']
            else:
                assert [ranks[j]-ts[j]-ts[j-1] for j in range(4)]==[0,2,4,2]
        else:
            assert ranks==[178,168,72,84] and ts==[107,60,12,71]
            # Select independent classes at L0, pass to the nonsingular quotient.
            omitted={r.bit_length()-1 for r in native['relations']}
            assert len(omitted)==2
            keep=[i for i in range(180) if i not in omitted]
            drop=lambda v:sum(((v>>i)&1)<<j for j,i in enumerate(keep))
            B[0]=[drop(B[0][i]) for i in keep]
            T[0]=[T[0][i] for i in keep]
            T[3]=list(map(drop,T[3]))
            assert list(map(rank,T))==ts
            A=[solve(B[(j+1)%4],T[j]) for j in range(4)]
            assert all(apply(A[j],v)==0 for j in range(4) for v in A[j-1])
            assert [ranks[j]-ts[j]-ts[j-1] for j in range(4)]==[0,1,0,1]

if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions')
    assert sys.argv[1:] in ([],['--compare'])
    ev=observe() if sys.argv[1:] else {}
    C=json.loads(Path('closed_ranks.json').read_text())
    N=json.loads(Path('native_w4.json').read_text())
    check('W4',W4,4,C['W4'],N,ev)
    check('C30#2',c30(),15,C['C30#2'],N,ev)
    print('Verified both closed calculations.' if not ev else 'Verified all submitted disk paths, selected matrices and W4 unit maps.')
