"""Reconstruct the graded witnesses and compare the two C26 cone classes.
Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
Use Python 3.10+. The JSON output uses 0-based generator and basis indices.
For q, an exponent triple (a,b,c) denotes E1^a E2^b E3^c, sums modulo 2.
"""
from itertools import product
import json
from check_lattices import j, KR, choose, solver, inside, kempe, cone, cert, F
from short_checks import rank

def dot(a,b):
    r=0
    for x,y in zip(a,b):
        if x and y:r^=F.mul[x][y]
    return r

def case(data):
    T,drop,us,adj=data
    web,nid=j.make_web_from_ccw(adj)
    K=j.enumerate_tait_web(web)
    vecs=j.get_1step_foams(web,nid,K,KR)
    loc=choose(vecs,T)
    bs=[vecs[i][1] for i in loc]
    deg=[vecs[i][0] for i in loc]
    assert 2*sum(deg)==6*drop
    bound=6*drop+max(d for d,v in vecs)-min(deg)
    assert bound<=42
    zero=[[dot(x,y) if a+b==0 else 0 for b,y in zip(deg,bs)] for a,x in zip(deg,bs)]
    assert set(sum(zero,[]))<={0,1}
    assert rank(zero)==T-drop
    block=[[z for z,b in zip(row,deg) if b==1] for row,a in zip(zero,deg) if a==-1]
    neg1=rank(block)
    out=dict(basis=loc,degrees=deg,drop=drop,one_step_count=len(vecs),
             degree_bound=bound,minus_one_vs_one_rank=neg1,
             minus_one_basis_count=deg.count(-1),u=[])
    if T==180: assert neg1==deg.count(-1)==19
    basis=[]
    choices={}
    tests={d:[] for d in us}
    cones=[cl for d,cl in kempe(web,K) if d==3] if T==192 else []
    cc=[[] for _ in cones]
    for p,xs in enumerate(cert.pts_xs):
        vs=j.get_1step_foams(web,nid,K,xs)
        B=[vs[i][1] for i in loc]
        assert [d for d,_ in vs]==[d for d,_ in vecs]
        solve,det=solver(B)
        assert det==F.pow(cert.Ds[p],drop)
        basis.append(B)
        for i,cl in enumerate(cones):
            cc[i].append(solve(cone(T,cl,xs)))
        for du in us:
            if not p:
                for i,(dw,y) in enumerate(vs):
                    if dw!=du+4:continue
                    z=solve(y)
                    k=next((k for k,d in enumerate(deg) if d==du+6 and z[k]),None)
                    if k is not None:
                        choices[du]=(i,k)
                        break
            tests[du].append(solve(vs[choices[du][0]][1]))
    u={}
    vectors={}
    for du in us:
        i,k=choices[du]
        q=[]
        polys={}
        for a,da in enumerate(deg):
            vals=[F.mul[D][col[a]] for D,col in zip(cert.Ds,tests[du])]
            ok,v,r=j.decompose_PD(cert,du+10-da,vals)
            assert ok
            assert all(z==F.mul[P][x]^F.mul[D][y] for z,P,x,D,y in zip(vals,cert.Ps,v,cert.Ds,r))
            ok,poly=cert.fit_f2_poly(du+6-da,v)
            assert ok
            if poly:polys[a]=poly
            q.append(v)
        assert q[k]==[1]*15
        for other in us:
            if other>du:assert not any(q[choices[other][1]])
        u[du]=[[F.mul[F.inv[D]][x] for x in val] for D,val in zip(cert.Ds,zip(*q))]
        vectors[du]=[[dot(v,col) for col in zip(*B)] for v,B in zip(u[du],basis)]
        for h,dh in enumerate(deg):
            vals=[dot(z,B[h]) for z,B in zip(vectors[du],basis)]
            assert cert.fit_f2_poly(dh+du,vals)[0]
        out["u"].append(dict(degree=du,witness=i,pivot=k,q=polys))
    for a,b in product(us,repeat=2):
        assert all(dot(x,y)==0 for x,y in zip(vectors[a],vectors[b]))
    if cones:
        assert len(cones)==2
        coeff=[]
        for C in cc:
            assert inside([[F.mul[D][z] for z in v] for v,D in zip(C,cert.Ds)],3,deg)
            hits=[]
            for a,b in product([0,1],repeat=2):
                vals=[[x ^ (y if a else 0) ^ (F.mul[e[0]][z] if b else 0)
                       for x,y,z in zip(v,t,s)] for v,t,s,e in zip(C,u[-3],u[-5],cert.pts_e)]
                if inside(vals,-3,deg):hits.append((a,b))
            assert len(hits)==1
            coeff.append(hits[0])
        out["C26_cones_mod_F0_in_order_u3_E1u5"]=coeff
    return out

if __name__=="__main__":
    for name in ("C26#1(D3h)","C28#2(Td)","C20#1(Ih)","C24#1(D6d)","C30#1(C2v)"):
        print(json.dumps({name:case(j.BENCHMARKS[name])},separators=(',',':')),flush=True)
