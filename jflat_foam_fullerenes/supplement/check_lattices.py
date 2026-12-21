"""Lattice checks. Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
Run with Python 3.10+ alongside verify_jflat_theorems.py.
Reuse its rotation input and foam reductions. Compute coordinates by ordinary
row inversion, test homogeneous cones, and check the C20 two-step generators
in every degree and coordinate. See Section 3 for the degree bounds.
"""
from collections import Counter
from itertools import combinations
from functools import reduce
from operator import xor
import verify_jflat_theorems as j
from verify_jflat_theorems import F

if not __debug__:
    raise SystemExit("Assertions are required")
cert = j.BinaryPolyCertifier()
KR = (1,F.exp[21],F.exp[42])
translations = [bytes(row)+bytes(192) for row in F.mul]
def pack(v):
    return int.from_bytes(bytes(v), "little")
def addmul(v,b,c):
    return v ^ pack(b.translate(translations[c])) if c else v

def choose(vecs, T):
    piv={}
    loc=[]
    for k in sorted(range(len(vecs)),key=lambda k:vecs[k][0]):
        v=pack(vecs[k][1])
        while v:
            c=((v & -v).bit_length()-1)//8
            x=v>>(8*c)&255
            if c not in piv:
                piv[c]=v.to_bytes(T,"little").translate(translations[F.inv[x]])
                loc.append(k)
                break
            v=addmul(v,piv[c],x)
        if len(piv)==T: break
    assert len(piv)==T
    return loc

def solver(basis):
    n=len(basis)
    ext=[pack(v) | (1<<(8*(i+n))) for i,v in enumerate(basis)]
    det=1
    for i in range(n):
        k=next(k for k in range(i,n) if (ext[k]>>(8*i))&255)
        ext[i],ext[k]=ext[k],ext[i]
        a=(ext[i]>>(8*i))&255
        det=F.mul[det][a]
        b=ext[i].to_bytes(2*n,"little").translate(translations[F.inv[a]])
        for t in range(n):
            ext[t]=pack(b) if t==i else addmul(ext[t],b,(ext[t]>>(8*i))&255)
    assert all(x&((1<<(8*n))-1)==1<<(8*i) for i,x in enumerate(ext))
    inv=[(v>>(8*n)).to_bytes(n,"little") for v in ext]
    def solve(v):
        w=0
        for i,x in enumerate(v):
            w=addmul(w,inv[i],x)
        return w.to_bytes(n,"little")
    for i,b in enumerate(basis):
        assert pack(solve(b))==1<<(8*i)
    return solve,F.mul[det][det]

def kempe(web,K):
    edges,cs,pos=K
    inc={v:[edges.index(a) for a in row] for v,row in web.adj.items()}
    counts={}
    left=set(range(len(cs)))
    while left:
        start=min(left)
        left.remove(start)
        block=[start]
        for i in block:
            c=cs[i][0]
            cycles=[]
            for a,b in combinations(range(3),2):
                free={t for t,x in enumerate(c) if x in (a,b)}
                count=0
                while free:
                    count+=1
                    seen=[free.pop()]
                    for k in seen:
                        for v in web.endpoints[edges[k]]:
                            for t in inc[v]:
                                if t in free:
                                    free.remove(t)
                                    seen.append(t)
                    z=list(c)
                    for t in seen: z[t]=a+b-z[t]
                    k=pos[tuple(z)]
                    if k in left:
                        left.remove(k)
                        block.append(k)
                cycles.append(count)
            counts[i]=tuple(cycles)
        deg={sum(counts[i]) for i in block}
        if len(deg)==1:
            yield deg.pop(),{i:counts[i] for i in block}

def cone(T,cycles,xs):
    v=[0]*T
    for i,nn in cycles.items():
        y=1
        for (a,b),h in zip(combinations(range(3),2),nn):
            y=F.mul[y][F.pow(F.sqrt[xs[a]^xs[b]],-h)]
        v[i]=y
    return v

def steps2(web,nid,K,xs):
    e=min(web.endpoints)
    w1,(_,a,d,c,b)=j.ih_move(web,e)
    K1=j.enumerate_tait_web(w1)
    # The last transfer in the reverse direction uses identical edge ids.
    assert K1[0]==K[0]==list(range(len(K[0])))
    z=j.get_1step_foams(w1,nid,K1,xs)
    pairs=[]
    for i,(s,_) in enumerate(K[1]):
        if s[a]==s[c] and s[b]==s[d] and s[a]!=s[b]:
            pairs.append((i,K1[2][s],F.sqrt[xs[s[a]]^xs[s[b]]]))
    for g,v in z:
        r=[0]*len(K[1])
        for t,u,f in pairs: r[t]=F.mul[v[u]][f]
        yield g+1,r

def inside(arr, d, deg):
    return all(cert.fit_f2_poly(d-di,[v[k] for v in arr])[0] for k,di in enumerate(deg))

def test(T):
    _,drop,_,adj=next(v for v in j.BENCHMARKS.values() if v[0]==T)
    web,nid=j.make_web_from_ccw(adj)
    K=j.enumerate_tait_web(web)
    vecs=j.get_1step_foams(web,nid,K,KR)
    loc=choose(vecs,T)
    deg=[vecs[i][0] for i in loc]
    bound=max(w[0] for w in vecs)-min(deg)+6*drop
    assert 2*sum(deg)==6*drop and bound<=42
    print("T",T,"number",len(vecs),"basis",sorted(Counter(deg).items()),
          "w range",min(v[0] for v in vecs),max(v[0] for v in vecs),
          "cleared degree <=",bound,flush=True)
    if T in (96,120):return
    cones=list(kempe(web,K))
    print("homogeneous classes",(list((d,len(c)) for d,c in cones)),flush=True)
    coords=[[] for _ in cones]
    pairs={}
    samples=[]
    for p,xs in enumerate(cert.pts_xs):
        ws=j.get_1step_foams(web,nid,K,xs)
        solve,det=solver([ws[i][1] for i in loc])
        assert det==F.pow(cert.Ds[p],drop)
        cv=[cone(T,cl,xs) for _,cl in cones]
        for q,vec in zip(coords,cv):q.append(solve(vec))
        if T==60:
            if p==0:
                ids=[k for k,(d,w) in enumerate(ws) if d==1]
                wt=next(k for k in ids if any(x and deg[i]==3 for i,x in enumerate(solve(ws[k][1]))))
            for r,g in zip(loc,deg):
                if g!=-3:continue
                v=ws[r][1]
                src=[i for i,(_,cyc) in enumerate(cones) if v[next(iter(cyc))]]
                assert len(src)==2 and all(x==a^b for x,a,b in zip(v,cv[src[0]],cv[src[1]]))
                assert pairs.setdefault(r,src)==src
            trial=list(steps2(web,nid,K,xs))
            if not p:ds=[d for d,_ in trial]
            assert [d for d,_ in trial]==ds
            samples.append((solve(ws[wt][1]),[solve(v) for _,v in trial]))
    for (d,cl),q in zip(cones,coords):
        bad=[k for k,b in enumerate(deg) if not cert.fit_f2_poly(-d-b,[v[k] for v in q])[0]]
        low=[(k,deg[k],x) for k,x in enumerate(q[0]) if x and deg[k]>-d]
        print("T",T,"d",d,"size",len(cl),"in F0",not bad,"failed coords",bad[:10],
              "negative degree at first point",low[:5],flush=True)
    if T!=60: return
    assert len(pairs)==9 and len(cert.pts_xs)==15
    print("C20 cone pairs by generator, identical at every point",pairs,flush=True)
    c=coords[0]
    for other in coords:
        assert inside([[a^b for a,b in zip(v,u)] for v,u in zip(c,other)],-3,deg)
    assert inside([[F.mul[x][D] for x in v] for v,D in zip(c,cert.Ds)],3,deg)
    assert inside([[x^F.mul[P][y] for x,y in zip(v[0],cv)] for v,P,cv in zip(samples,cert.Ps,c)],1,deg)
    pivot=next(k for k,g in enumerate(deg) if g==3 and c[0][k])
    assert all(v[pivot]==F.inv[D] for v,D in zip(c,cert.Ds))
    print("C20 all cone differences in F0, D cone in F0, P cone witness",wt,"pivot",pivot)
    assert len(ds)==2196 and max(ds)-min(deg)+6*drop<=42
    for i,d in enumerate(ds):
        y=[r[i] for _,r in samples]
        ok,h,_=j.decompose_PD(cert,d-deg[pivot]+6,[F.mul[v[pivot]][D] for v,D in zip(y,cert.Ds)])
        assert ok
        sub=[[x^F.mul[F.mul[P][a]][z] for x,z in zip(v,cv)]
             for v,P,a,cv in zip(y,cert.Ps,h,c)]
        assert inside(sub,d,deg),(i,d)
    print("C20 all two-step coordinates in M1 by direct interpolation",sorted(Counter(ds).items()),flush=True)

if __name__=="__main__":
    for T in (192,180,60,96,120):test(T)
