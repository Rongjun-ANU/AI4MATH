"""Geometric checks for both W4 routines.
Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
Run with Python 3.10+ and the original verify_jflat_theorems.py.
The accompanying proof supplies the PL embeddings and the universal argument.
This script checks the finite hypotheses, including both implementations'
actual reduction paths. It uses neither the engine nor the prior transfer code.
"""
from collections import Counter
from itertools import product
from functools import cache
import sys
import verify_jflat_theorems as submission

POINTS = ((2,48,17),(1,59,58))
SHIFT = (1,1,2,1)
PERM = (27,25,20,19,24,18,23,26,22,21,9,14,8,13,7,12,6,17,11,16,10,15,3,2,1,0,5,4)

def capture(fn):
    # Read the original nested generators and actual arrays at function return.
    out = {}
    def watch(frame,event,arg):
        if frame.f_code is fn.__code__:
            frame.f_trace_lines=False
            if event=='return':
                out.update(frame.f_locals)
            return watch
    was=sys.gettrace()
    try:
        sys.settrace(watch)
        fn()
    finally:
        sys.settrace(was)
    return out

def rot(t):
    return min(t[i:]+t[:i] for i in range(3))

def canon(g):
    return tuple(sorted(rot(r) for r in g))

@cache
def sphere(g):
    """Connected cellular rotation map of genus zero. Reject loops."""
    n=len(g)
    assert n and all(len(r)==len(set(r))==3 for r in g)
    inc={}
    for v,r in enumerate(g):
        for e in r:
            inc.setdefault(e,[]).append(v)
    assert all(len(u)==2 for u in inc.values())
    twin={(v,e):(w,e) for e,(a,b) in inc.items() for v,w in ((a,b),(b,a))}
    nxt={(v,e):(v,r[(i+1)%3]) for v,r in enumerate(g) for i,e in enumerate(r)}
    start=next(iter(twin))
    reached={start}
    queue=[start]
    for d in queue:
        for u in (twin[d],nxt[d]):
            if u not in reached:
                reached.add(u)
                queue.append(u)
    assert len(reached)==3*n
    count=0
    while reached:
        count+=1
        d=start=next(iter(reached))
        while d in reached:
            reached.remove(d)
            d=nxt[twin[d]]
        assert d==start
    assert n-len(inc)+count==2
    return count

def colors(g):
    """Independent edge recursion with endpoint masks, no vertex permutations."""
    ends={}
    for v,r in enumerate(g):
        for e in r:
            ends.setdefault(e,[]).append(v)
    c=[-1]*(1+max(ends))
    mask=[0]*len(g)
    def visit(todo):
        if not todo:
            assert all(m==7 for m in mask)
            yield tuple(c)
            return
        def used(e):
            a,b=ends[e]
            return mask[a]|mask[b]
        e=max(todo,key=lambda e:used(e).bit_count())
        a,b=ends[e]
        for i in range(3):
            if used(e)&(1<<i): continue
            c[e]=i
            mask[a]^=1<<i
            mask[b]^=1<<i
            yield from visit(todo-{e})
            mask[a]^=1<<i
            mask[b]^=1<<i
            c[e]=-1
    return sorted(visit(set(ends)))

def join_labels(pairs):
    # Follow exterior arc identifications, including a port paired to itself.
    p={e:e for pair in pairs for e in pair}
    for a,b in pairs:
        i,j=p[a],p[b]
        p={x:min(i,j) if y in (i,j) else y for x,y in p.items()}
    return p

def smooth(rest,pairs):
    p=join_labels(pairs)
    new=tuple(tuple(p.get(x,x) for x in r) for r in rest)
    circles=set(p.values())-{e for r in new for e in r}
    return new,circles

def verify_path(g,path):
    """Reverse an expansion, checking its planar support directly on rotations."""
    for idx,(kind,r,x,cs) in enumerate(path):
        sphere(g)
        n=len(r)
        assert len(set(r))==n==dict(T=3,B=2,S=4,Z=1)[kind]
        assert set(x).isdisjoint(r)
        if kind=='Z':
            # x encoded (a,d,b,c).
            a,d,b,c=x
            assert idx==0 and len(set(x))==4
            nodes=[(r[0],a,b),(r[0],c,d)]
        else:
            # The adjacent cyclic sectors on the empty side certify a face.
            # Each vertex is used once. External strands can coincide.
            assert len(x)==n
            nodes=[(r[i-1],x[i],r[i]) for i in range(n)]
        sub=list(canon(g))
        for v in nodes:
            sub.remove(rot(v))
        assert not any(set(t)&set(r) for t in sub)
        if kind=='T':
            g=tuple(sub)+(x,)
            assert not cs
        else:
            g,circles=smooth(sub,list(zip(x[::2],x[1::2])))
            assert set(cs)==circles and len(cs)==len(circles)
        # No other component, hidden circle or locally nested cap is needed.
        assert len(cs)==(idx==len(path)-1)
    assert not g and path[-1][0]=='B'

def from_darts(first,ops,cs):
    # Use persistent minimal original dart labels as edge identifiers.
    names={i:min(i,j) for i,j in first['MATE'].items()}
    g=tuple(tuple(names[i] for i in row) for row in first['ROWS'])
    p=[]
    for t,x,r in ops:
        if t=='Z':
            a,b,c,d=x
            x=(a,d,b,c)
        x=tuple(names[u] for u in x)
        r=tuple(names[u] for u in r)
        if t!='T':
            lab=join_labels(list(zip(x[::2],x[1::2])))
            names={i:lab.get(e,e) for i,e in names.items()}
        p.append((t,r,x,()))
    p[-1]=(*p[-1][:3],tuple(names[i] for i in cs))
    return g,tuple(p)

def geometry(g,path,cols):
    """Get chi by sewing disks along intervals. No polygon weights."""
    verify_path(g,path)
    slots=[]
    for t,r,x,cs in path:
        if t=='B': slots.append((r[0],2))
        slots.extend((u,3) for u in cs)
    base=sum({'Z':1,'T':0,'S':0,'B':-1}[t]-2*len(cs) for t,r,x,cs in path)
    data={}
    for j,c in enumerate(cols):
        h=[0]*3
        for t,r,x,cs in path:
            z=tuple(c[i] for i in x)
            a=tuple(c[i] for i in r)
            if t=='T':
                if len(set(z))!=3: break
                # The two-color link is a 4-cycle; subtract one input arc.
                assert all(len({z[i],a[i],a[i-1]})==3 for i in range(3))
                continue
            if z[::2]!=z[1::2]: break
            if t=='S' and a[1]!=a[3]: break
            if t=='Z':
                assert len({z[0],z[2],a[0]})==3
                extra=(a[0],)
            elif t=='B':
                assert len({z[0],a[0],a[1]})==3
                extra=a
            else:
                assert t=='S'
                assert all(len({z[i],a[i],a[1]})==3 for i in (0,2))
                extra=(a[0],a[2],a[1])
            # Each retained input arc has one continued disk and cancels.
            for k in range(3):
                h[k]+=sum(i!=k for i in extra)-(2 if t=='S' else 1)
                h[k]+=sum(c[u]!=k for u in cs)
        else:
            assert -sum(h)==base
            data[j]=(tuple(h),tuple(c[e] for e,_ in slots))
    return base,slots,data

def mul(x,y):
    z=0
    while y:
        if y&1: z^=x
        x<<=1
        if x&64: x^=67
        y>>=1
    return z

@cache
def power(x,k):
    assert x
    r=1
    for _ in range(k%63):
        r=mul(r,x)
    return r

@cache
def value(pt,h,dots):
    # Use the unique square root in GF(64), not a discrete logarithm.
    a=1
    for i in range(3):
        a=mul(a,power(pt[i],dots[i]))
        a=mul(a,power(pt[i-1]^pt[i-2],-32*h[i]))
    return a

def terms(data,ds):
    for i,(h,slots) in data.items():
        dots=[0,0,0]
        for j,d in zip(slots,ds): dots[j]+=d
        yield i,(tuple(dots),h)

def native_words(second):
    ends=[]
    for j,(g,cols) in enumerate(zip(second['webs'],second['cols'])):
        assert colors(g)==cols
        rec=[]
        ps=list(second['words'](g,j==0))
        for path in ps:
            base,slots,data=geometry(g,path,cols)
            for ds in product(*(range(n) for _,n in slots)):
                d=base+2*sum(ds)
                xy=[bytearray(len(cols)) for _ in POINTS]
                for i,(p,h) in terms(data,ds):
                    for t,pt in enumerate(POINTS):
                        xy[t][i]=value(pt,h,p)
                rec.append((d,bytes(xy[0]),bytes(xy[1])))
        assert sorted(rec,key=lambda r:r[0])==second['samples'][j]
        ends.append((sphere(g),len(cols),len(ps),len(rec),sum(map(len,ps))))
        print('corner',j,'faces/colorings/paths/words/patches',ends[-1])
    assert [e[2] for e in ends]==[294,14,8,7]
    assert [e[3] for e in ends]==[4248,168,72,84]
    assert sum(s[0]==8 for s in second['samples'][0])==6

def dart_words(first,second):
    G=first['G']
    web=second['WEB']
    edge=lambda e: [PERM[i] for i,row in enumerate(web) if e in row]
    assert set(edge(4))==set(first['MARK'])=={20,25}
    assert len(set(PERM))==len(web)
    g=tuple(tuple(next(u for u in edge(e) if u!=PERM[i])
                  for e in r) for i,r in enumerate(web))
    direct=all(rot(g[i])==rot(G[PERM[i]]) for i in range(28))
    reverse=all(rot(g[i][::-1])==rot(G[PERM[i]]) for i in range(28))
    assert direct!=reverse
    print('notebook to dart rotation sign',int(direct)-int(reverse))
    paths=Counter()
    all_entries={}
    for e in first['EDGES']:
        rows,m,z=first['smooth'](e)
        for ops,cs in first['reductions'](rows,m,[z],[]):
            g,p=from_darts(first,ops,cs)
            names={d:min(d,f) for d,f in first['MATE'].items()}
            cols=first['cols']
            if not paths:
                assert len(set(cols))==len(cols)==180
                for c in cols:
                    assert all(c[d]==c[names[d]] for d in names)
                    assert all(set(c[i] for i in r)=={0,1,2} for r in g)
            base,slots,dat=geometry(g,p,cols)
            paths[e]+=1
            for ds in product(*(range(n) for _,n in slots)):
                d=base+2*sum(ds)
                if not -6<=d<=6: continue
                key=(e,tuple(ops),tuple(cs),d,ds)
                assert key not in all_entries
                all_entries[key]=dict(terms(dat,ds))
    n=len(all_entries)
    for d in range(-6,7):
        for e in first['EDGES']:
            for desc,row in first['generate'](e,d,first['cols']):
                k=(e,tuple(desc['operations']),tuple(desc['circles']),d,desc['dots'])
                assert all_entries.pop(k)==row
    assert not all_entries and n==4242 and paths[first['MARK']]==7
    print('dart paths, marked paths, words including all dot and Euler data',
          sum(paths.values()),paths[first['MARK']],n)

def middle(second):
    W,H,A,B=second['webs']
    assert (1,12,4) in W and (4,13,5) in W
    rest=[r for r in W if 4 not in r]
    assert canon(H)==canon(rest+[(4,5,1),(4,12,13)])
    for g,p in ((A,[(1,12),(13,5)]),(B,[(1,5),(12,13)])):
        r,cs=smooth(rest,p)
        assert not cs and canon(r)==canon(g)
    def boundary(i,c):
        e=(1,12,13,5) if i<2 else (1,1,5,5) if i==2 else (1,12,12,1)
        return tuple(c[m] for m in e),tuple(c[m] for m in range(1,43)
                                            if m not in (1,4,5,12,13))
    # Every boundary signature has a unique extension in each incident corner.
    books={}
    for j,cols in enumerate(second['cols']):
        for i,c in enumerate(cols):
            bk=books.setdefault(boundary(j,c),{})
            assert j not in bk
            bk[j]=i
    matches=[[] for _ in range(4)]
    typ=((0,1,0,1),(0,0,1,1),(0,0,0,0),(0,1,1,0))
    for (legs,_),where in books.items():
        a=legs[0]
        assert len(set(legs))<=2
        j=typ.index(tuple(int(t!=a) for t in legs))
        k=(j+1)%4
        assert set(where)=={j,k}
        # Count incoming bicolored arcs by boundary endpoints. Each compatible
        # two-color patch is one disk unless no color survives (saddle).
        h=tuple(int(any(t!=q for t in legs))-sum(t!=q for t in legs)//2 for q in range(3))
        assert -sum(h)==SHIFT[j]
        v=tuple(value(pt,h,(0,0,0)) for pt in POINTS)
        matches[j].append((where[j],where[k],*v))
    assert [len(x) for x in matches]==[108,60,12,72]
    for j,a in enumerate(matches):
        assert sorted(a)==sorted(second['match'](second['cols'],j))
    print('distinct exterior colorings and four patch counts',len(books),[len(x) for x in matches])

def main():
    assert __debug__
    second=capture(submission.verify_w4_enlargement_exhaustion)
    assert second['POINTS']==POINTS and second['SHIFT']==SHIFT
    middle(second)
    native_words(second)
    first=capture(submission.verify_w4_closed_minor_and_twopoint)
    assert first['pts']==POINTS
    dart_words(first,second)
    print('All finite geometric checks passed.')

if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions')
    main()
