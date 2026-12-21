"""Short checks for Jflat.
Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
Run with Python 3.10+ alongside verify_jflat_theorems.py.
"""
from collections import Counter
from itertools import combinations, permutations
import sys
import verify_jflat_theorems as j
from check_lattices import kempe, cone, KR, cert, choose
F=j.F
if not __debug__: raise SystemExit("Enable assertions")

# Independent scalar elimination, with rightmost pivots.
def rank(rows):
    basis={}
    for s in rows:
        v=list(s)
        for k in reversed(range(len(v))):
            if not v[k]:continue
            if k not in basis:
                a=F.inv[v[k]]
                basis[k]=[F.mul[a][i] for i in v]
                break
            t=F.mul[v[k]]
            v=[x^t[y] for x,y in zip(v,basis[k])]
    return len(basis)

def quick20():
    from check_lattices import steps2
    T,_,_,adj=j.BENCHMARKS["C20#1(Ih)"]
    w,nid=j.make_web_from_ccw(adj)
    x=cert.pts_xs[0]
    inv=tuple(F.inv[F.sqrt[x[a]^x[b]]] for a,b in combinations(range(3),2))
    w1,_=j.ih_move(w,0)
    missed=[]
    total=0
    assert len(w1.endpoints)==30
    for e in sorted(w1.endpoints):
        w2,_=j.ih_move(w1,e)
        a=j.reduce_web_basis_gf64(w2,[nid[0]+50],x,inv)
        b=j.reduce_web_basis_gf64(w2,[nid[0]],x,inv)
        assert a==b
        if a is None:missed.append(e)
        else:total+=len(a[1])
    assert missed==[0] and total==2196
    ds=Counter(d for d,v in steps2(w,nid,j.enumerate_tait_web(w),x))
    assert sum(ds.values())==total and ds[-3]==68
    print("C20 missing second bases",missed,"degree counts",sorted(ds.items()))

def quick26():
    T,_,_,adj=j.BENCHMARKS["C26#1(D3h)"]
    web,nid=j.make_web_from_ccw(adj)
    K=j.enumerate_tait_web(web)
    w=j.get_1step_foams(web,nid,K,KR)
    blocks=[cl for d,cl in kempe(web,K) if d==3]
    assert len(blocks)==2
    for cl in blocks:
        assert len(cl)==6 and set(cl.values())=={(1,1,1)}
    cones=[cone(T,c,KR) for c in blocks]
    assert all(set(c)=={0,1} for c in cones)
    # Degree -5 times R_2 vanishes at E1=0. There are no lower generators.
    assert min(d for d,v in w)==-5
    mn=[v for d,v in w if d==-3]
    print("C26 KR classes, zero-based:",[sorted(c) for c in blocks])
    # A 20-term linear functional separating both cones. No division
    # or rank computation is required to check this witness.
    support=((2,3,22,25),(1,5,6,7,12,13,15,16),(0,4,10,11,23,24,26,27))
    def test(v):
        z=0
        for a,indices in zip(KR,support):
            for i in indices:z^=F.mul[a][v[i]]
        return z
    assert KR==(1,59,58)
    assert len(mn)==654 and all(test(v)==0 for v in mn)
    assert [test(c) for c in cones]==[1,1]
    print("C26 separating functional on 654 rows and two cones",Counter(map(test,mn)),list(map(test,cones)))
    assert len(mn)==654 and rank(mn)==31
    assert all(rank(mn+[c])==32 for c in cones)
    assert rank(mn+cones)==32 and rank(mn+[[a^b for a,b in zip(*cones)]])==31
    print("degree -3 rows",len(mn),"rank",rank(mn),"single ranks",[rank(mn+[c]) for c in cones],
          "both",rank(mn+cones),"sum",rank(mn+[[a^b for a,b in zip(*cones)]]))
    loc=choose(w,T)
    x=cert.pts_xs[0]
    w2=j.get_1step_foams(web,nid,K,x)
    B=[w2[k][1] for k in loc]
    # Direct inversion using the submitted, unmodified routine.
    inv=j.gf64_invert(B)
    assert inv is not None
    for cl in blocks:
        c=cone(T,cl,x)
        coeff=[]
        for k in range(T):
            a=0
            for i,t in enumerate(c):a^=F.mul[t][inv[i][k]]
            coeff.append(a)
        assert all(not c[i] or c[i]==F.inv[F.sqrt[cert.Ds[0]]] for i in range(T))
        print("point",x,"basis position 35 generator",loc[35],"degree",w2[loc[35]][0],"coefficient",coeff[35])
        assert w2[loc[35]][0]==-1 and coeff[35]==18

def surfaces():
    # Record the return values of local checks without changing their logic.
    store={}
    def record(frame,ev,arg):
        if frame.f_code is j.verify_surface_theorems.__code__ and ev=="return":
            for k in ("basis6","gram6","k33_cols","v0_indices","vecs_p"):store[k]=frame.f_locals[k]
    sys.setprofile(record)
    try:j.verify_surface_theorems()
    finally:sys.setprofile(None)
    print("K33 selected degrees",[d for d,v in store['basis6']],"Gram",store["gram6"])
    print("nonzero char-101 columns",sum(any(c) for c in zip(*store["vecs_p"])))
    # Test the very same column formula away from E1=E2=0.
    # For the first edge (0,1), the two matched colors run over six ordered pairs.
    pairs=[]
    for t in store["v0_indices"]:
        c=store["k33_cols"][t]
        assert c[0,5]==c[4,1] and c[0,3]==c[2,1]
        pairs.append((c[0,5],c[0,3]))
    assert sorted(pairs)==list(permutations(range(3),2))
    for xs in [KR,cert.pts_xs[0]]:
        s=0
        for a,b in pairs:s^=F.mul[xs[a]][F.pow(xs[a]^xs[b],-2)]
        e=xs[0]^xs[1]^xs[2]
        p=F.pow(e,2)
        d=1
        for a,b in combinations(xs,2):
            p^=F.mul[a][b]
            d=F.mul[d][a^b]
        assert s==F.mul[p][F.inv[d]]
        print("K33 naive generic degree -2 pairing",xs,"=",s,"P =",p,"D =",d)
    g=j.build_toroidal_fullerene(3,1,2)
    g[0].reverse()
    print("genus-two K33 charge histogram",j.enumerate_tait_and_vigneron(g)[-1])

if __name__=="__main__":
    surfaces()
    quick26()
    quick20()
