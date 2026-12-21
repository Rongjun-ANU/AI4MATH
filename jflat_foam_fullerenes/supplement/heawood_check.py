"""Independent check of the mod-four classification.
Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
Standard library only. Builds both rotations independently of the main verifier.
Run with Python 3.10+ and assertions enabled. Prints a TSV of the original census.
"""
from collections import Counter
from itertools import permutations
import sys

def triples(limit):
    for p in range(2,limit+1):
        for q in range(1,limit//p+1):
            for t in range(2 if q==1 else 0,p):
                yield p,q,t

def rotations(p,q,t):
    # b vertices come first, then the a vertices. Use row-major indexing.
    n=p*q
    def v(i,j):
        delta,j=divmod(j,q)
        return (i+delta*t)%p+j*p
    rows=[(i,j) for j in range(q) for i in range(p)]
    b=[(n+v(i,j),n+v(i+1,j),n+v(i,j+1)) for i,j in rows]
    a=[(v(i,j),v(i-1,j),v(i,j-1)) for i,j in rows]
    g=b+a
    assert all(len(set(r))==3 and all(g[w][k]==i for k,w in enumerate(r))
               for i,r in enumerate(g))
    return g

def canonical(g):
    # Translations move any root of a fixed part to its index zero.
    def code(u,s,direction):
        ids={u:0}
        queue=[(u,s)]
        out=[]
        for x,offset in queue:
            for k in range(3):
                y=g[x][(offset+direction*k)%3]
                if y not in ids:
                    ids[y]=len(ids)
                    queue.append((y,g[y].index(x)))
                out.append(ids[y])
        assert len(ids)==len(g)
        return tuple(out)
    return min(code(u,s,d) for u in (0,len(g)//2) for s in range(3) for d in (-1,1))

def faces(g):
    left={(i,w) for i,r in enumerate(g) for w in r}
    count=0
    while left:
        a,b=start=next(iter(left))
        vs=[]
        while (a,b) in left:
            left.remove((a,b))
            vs.append(a)
            a,b=b,g[b][(g[b].index(a)+1)%3]
        assert (a,b)==start and len(vs)==len(set(vs))==6
        count+=1
    assert 2*count==len(g)

def first_matching(p,q,t,g):
    n=p*q
    assert n%2
    # Return a matching as the permutation b_i -> a_f(i).
    if q==1 and t>(p+1)//2:
        v=p+1-t
        f=first_matching(p,1,v,rotations(p,1,v))
        if f is None:return None
        return [(-f[(-i-1)%p])%p for i in range(p)]
    if q>1:
        h=(-t)%p
        if not h%2:h+=p
        word=[]
        for _ in range(q):
            k=min(p-1,h)
            word.extend([1]*k+[2])
            h-=k
        assert h==0
    elif t%2==0:
        word=[1]*(p-t)+[2]
    elif (p,t)==(7,3):
        return None
    else:
        b=(p+t-2)//(t-1)
        if not b%2:b+=1
        a=2*p-t*b
        L=a+b
        assert a>0 and a%2 and b%2 and L<=p
        word=[1+((k+1)*b//L-k*b//L) for k in range(L)]
    assert word.count(1)%2 and word.count(2)%2
    x=0
    f=list(range(n))
    for d in word:
        assert f[x]==x
        f[x]=g[x][d]-n
        x=f[x]
    assert x==0 and sorted(f)==list(range(n))
    return f

def extend(f,g):
    n=len(f)
    colors=[[-1]*3 for _ in g]
    for i,y in enumerate(f):
        k=g[i].index(y+n)
        colors[i][k]=colors[y+n][k]=0
    # Alternately color every even cycle of the 2-factor.
    for i,r in enumerate(colors):
        if -1 not in r:continue
        x,c=i,1
        while -1 in colors[x]:
            d=colors[x].index(-1)
            y=g[x][d]
            assert colors[y][d]==-1
            colors[x][d]=colors[y][d]=c
            x,c=y,3-c
        assert x==i and c==1
    return colors

def check(g,col):
    n=len(g)//2
    assert all(sorted(r)==[0,1,2] and all(col[y][k]==r[k] for k,y in enumerate(g[i]))
               for i,r in enumerate(col))
    minus=sum((r[1]-r[0])%3!=1 for r in col)
    if n%2:
        negatives=0
        for c in range(3):
            ds=[row.index(c) for row in col[:n]]
            perm=[g[i][d]-n for i,d in enumerate(ds)]
            seen=set()
            sign=0
            for u in range(n):
                if u in seen:continue
                v=u
                sign^=1
                while v not in seen:
                    seen.add(v)
                    v=perm[v]
                    sign^=1
                assert v==u
            assert sign==ds.count(1)%2 * (ds.count(2)%2)
            negatives+=sign
        assert negatives%2==minus%2
    return 2*n-2*minus

def search(g,exhaust):
    """Direct Tait enumeration, fixing the three colors at vertex zero."""
    colors=[[-1]*3 for _ in g]
    colors[0]=[0,1,2]
    for k,w in enumerate(g[0]):colors[w][k]=k
    dist=Counter()
    def recurse():
        u=min(range(len(g)),key=lambda x: colors[x].count(-1) or 4)
        if -1 not in colors[u]:
            v=check(g,colors)
            dist[v]+=3
            dist[-v]+=3
            return not exhaust and v==0
        ks=[k for k in range(3) if colors[u][k]<0]
        for cs in permutations([c for c in range(3) if c not in colors[u]]):
            if any(c in colors[g[u][k]] for k,c in zip(ks,cs)):continue
            for k,c in zip(ks,cs):colors[u][k]=colors[g[u][k]][k]=c
            if recurse():return True
            for k in ks:colors[u][k]=colors[g[u][k]][k]=-1
        return False
    recurse()
    return dist

def main(limit):
    assert limit>=25
    classes={}
    total=small=exhaustive=0
    special=[]
    print("p\tq\tt\tmap_id\tconstructed_charge\tzero_charge_exists")
    for p,q,t in triples(limit):
        n=p*q
        total+=1
        g=rotations(p,q,t)
        f=first_matching(p,q,t,g) if n%2 else None
        if n%2 and f is None:
            special.append((p,q,t))
            v=None
        else:
            c=extend(f,g) if n%2 else [[0,1,2] for _ in g]
            v=check(g,c)
            assert v%4==0,(p,q,t,v)
        if n>25:continue
        small+=1
        faces(g)
        k=canonical(g)
        if k not in classes:
            full=n<=12
            dist=search(g,full)
            if full:exhaustive+=sum(dist.values())
            assert bool(dist[0])==(v is not None),(p,q,t,dist)
            if v is None:assert dist=={-14:3,-2:21,2:21,14:3}
            classes[k]=(len(classes)+1,bool(dist[0]))
        i,zero=classes[k]
        assert zero==(v is not None)
        print(p,q,t,i,'NA' if v is None else v,int(zero),sep='\t')
    assert small==449 and len(classes)==107
    assert special==[(7,1,3),(7,1,5)] and sum(z for i,z in classes.values())==106
    print("triples",total,"witnesses",total-len(special),"exceptions",special,
          "maps through 25",len(classes),"full colorings through 12",exhaustive,file=sys.stderr)

if __name__=='__main__':
    if not __debug__:raise SystemExit("Run with assertions")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 100)
