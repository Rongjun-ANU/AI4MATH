"""Conditional diagnostic on W4. Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
Read the exported q polynomials. Compare the specialized paired maps and the
hypothetical complex with F1 at L0. No regularity assumption for u is proved.
"""
import json
from pathlib import Path
from unittest.mock import patch
from collections import Counter
import check_rows as r
from check_lattices import j, F, KR, choose
from witnesses import dot

def audit_reduction(orbit,spaces,both,piv,deg):
    """Rebuild F0 before reduction and test descent through its radical."""
    a=spaces[0]
    assert a.deg[piv]==-5 and deg[piv]==1
    assert [i for i,d in enumerate(a.deg) if d!=deg[i]]==[piv]
    # On F0 replace u by E*u. The incidence maps use the same E=1 columns.
    def specialize(domain,codomain,col,shift):
        ans=[]
        for x,d in zip(col,domain,strict=True):
            low=0
            for j,h in enumerate(codomain):
                if x>>j & 1:
                    assert d+shift>=h and (d+shift-h)%6==0
                    if d+shift==h:low|=1<<j
            ans.append(low)
        return ans
    dd=[deg]+[x.deg for x in spaces[1:]]
    m=[specialize(dd[i],dd[(i+1)%4],both[i][0],s) for i,s in enumerate((1,1,2,1))]
    assert m[1]==both[1][1] and m[2]==both[2][1]
    assert not m[0][piv] and both[0][0][piv]
    assert all(not r.apply(m[i],x) for i in range(4) for x in m[i-1])
    # At zero, the row and column of E*u vanish in F0. Compute the
    # radical as binary combinations of columns with the same degree.
    mask=((1<<a.T)-1)^(1<<piv)
    gram=[x & mask if i!=piv else 0 for i,x in enumerate(a.gram)]
    keep=[]
    rad=[]
    basis={}
    for i,z in enumerate(gram):
        coeff=1<<i
        while z:
            k=z.bit_length()
            if k not in basis:
                basis[k]=(z,coeff)
                keep.append(i)
                break
            w,c=basis[k]
            z^=w
            coeff^=c
        if not z:rad.append(coeff)
    assert len(keep)==178 and len(rad)==2 and 1<<piv in rad
    supp=lambda z:[i for i in range(a.T) if z>>i & 1]
    assert sorted([sorted({deg[i] for i in supp(v)}) for v in rad])==[[1],[5]]
    assert all(r.apply(m[0],v)==0 for v in rad)
    def project(v):
        z=r.apply(gram,v)
        coef=0
        while z:
            w,c=basis[z.bit_length()]
            z^=w
            coef^=c
        assert all(i in keep for i in supp(coef))
        return sum(((coef>>k)&1)<<j for j,k in enumerate(keep))
    # Which radical vectors of the F0 fiber lie in the incoming image?
    inc=m[3]
    hit=[r.rank(inc+[v])==r.rank(inc) for v in rad]
    print('edge',orbit,'F0 raw ranks',list(map(r.rank,m)),'radical supports',
          list(map(supp,rad)),'in incoming image',hit)
    assert list(map(supp,rad))==[[112],[178]] and hit==[False,True]
    assert list(map(r.rank,m))==[107,60,12,72]
    # Explicit dual witness: choose a degree -4 target entry of the
    # E=1 outgoing map on degree 1. It vanishes on the incoming image.
    target=next(i for i in range(len(dd[1])) if both[0][0][piv]>>i & 1)
    assert dd[1][target]==-4
    witness=sum(1<<j for j,x in enumerate(both[0][0]) if deg[j]==1 and x>>target & 1)
    assert witness>>piv & 1 and all((x&witness).bit_count()%2==0 for x in inc)
    # At degree +1 there is no E times degree -5 in F0. Hence the
    # homogeneous integral kernel can be read off at E=1 with all rows kept.
    src=[j for j,d in enumerate(deg) if d==1]
    src3=[j for j,d in enumerate(dd[3]) if d==0]
    integral=[both[0][0][j] for j in src]
    raw=[m[0][j] for j in src]
    incoming=[inc[j] for j in src3]
    assert min(deg)==-6 and -5 not in deg
    assert all(not r.apply(both[0][0],z) for z in incoming)
    assert all(z==both[3][0][j] for j,z in zip(src3,incoming))
    assert all(all(deg[k]==1 for k in supp(z)) for z in incoming)
    dims=(len(src),r.rank(integral),r.rank(raw),r.rank(incoming),
          r.rank(incoming+[1<<piv]))
    assert dims==(20,16,15,4,5)
    assert all(supp(z)==[] or all(dd[1][k] in (-4,2) for k in supp(z)) for z in integral)
    print("degree +1 audit",orbit,dims,"incoming supports",[(j,supp(z)) for j,z in zip(src3,incoming)])
    # Export all columns, including zeros, in precisely the tested bases.
    blk={"edge":orbit,"F0_deg1":src,"K1_deg0":src3,
         "d3":{str(j):supp(z) for j,z in zip(src3,incoming)},
         "d0_at_1":{str(j):supp(z) for j,z in zip(src,integral)},
         "d0_at_0":{str(j):supp(z) for j,z in zip(src,raw)},
         "separator":supp(witness),"pivot":piv}
    print("BLOCK",json.dumps(blk,sort_keys=True,separators=(",",":")))
    # Find a degree 4 source whose image is the degree 5 radical vector.
    ib={}
    for j,x in enumerate(inc):
        if dd[3][j]!=4:continue
        coeff=1<<j
        while x:
            k=x.bit_length()
            if k not in ib:
                ib[k]=x,coeff
                break
            w,v=ib[k]
            x^=w
            coeff^=v
    x=rad[1]
    pre=0
    while x:
        w,v=ib[x.bit_length()]
        x^=w
        pre^=v
    assert r.apply(inc,pre)==rad[1]
    print('edge',orbit,'functional support',supp(witness),'degree 4 preimage',supp(pre))
    dd[0]=[deg[i] for i in keep]
    m[0]=[m[0][i] for i in keep]
    m[3]=[project(z) for z in m[3]]
    assert all(not r.apply(m[i],x) for i in range(4) for x in m[i-1])
    ranks=list(map(r.rank,m))
    h=[len(d)-ranks[i]-ranks[i-1] for i,d in enumerate(dd)]
    assert ranks==[107,60,12,71] and h==[0,1,0,1]
    graded=[]
    for i,ds in enumerate(dd):
        prof={}
        for d in sorted(set(ds)):
            idx=[k for k,x in enumerate(ds) if x==d]
            mask=sum(1<<k for k in idx)
            b=len(idx)-r.rank([m[i][k] for k in idx])-r.rank([x&mask for x in m[i-1]])
            if b:prof[d]=b
        assert sum(prof.values())==h[i]
        graded.append(prof)
    assert graded==[{}, {-4:1}, {}, {4:1}]
    print('edge',orbit,'F0 modulo radical',ranks,'H',h,'graded H',graded)

def solve_at(orbit,adj,data,w,td,vectors):
    old=r.Corner
    piv=data['u'][0]['pivot']
    def construct(h,g,outer,legs,ends):
        if h is not g:return old(h,g,outer,legs,ends)
        assert all(g[i]==x for i,x in enumerate(adj))
        a=old.__new__(old)
        a.T=len(td[1])
        a.kind="hypothetical F1"
        a.rows={}
        for i,(s,_) in enumerate(td[1]):
            c={}
            for eid,x in zip(td[0],s):
                y,z=w.endpoints[eid]
                c[y,z]=c[z,y]=x
            key=tuple(c[x,next(y for y in g[x] if y in ends)] for x in legs)+tuple(c[e] for e in outer)
            a.rows[key]=i
        assert len(a.rows)==a.T
        a.deg=data['degrees'][:]
        a.deg[piv]=-5
        a.basis=[bytes((0,*KR).index(x) for x in row) for row in vectors]
        a.piv={}
        for i,row in enumerate(a.basis):
            lo,hi=r.pack(row)
            z=lo|(hi<<a.T)
            coef=1<<i
            while z:
                k=z.bit_length()
                if k not in a.piv:
                    a.piv[k]=z,coef
                    break
                v,t=a.piv[k]
                z^=v;coef^=t
        assert len(a.piv)==a.T
        a.gram=[]
        for i,x in enumerate(vectors):
            col=0
            for k,y in enumerate(vectors):
                b=dot(x,y)
                d=a.deg[i]+a.deg[k]
                assert not b or (b==1 and d>=0 and d%6==0)
                if b and not d:col|=1<<k
            a.gram.append(col)
        assert r.rank(a.gram)==a.T
        return a
    with patch.object(r,"Corner",construct):
        spaces=r.build(28,180,orbit)
    both=[r.differential(spaces[i],spaces[(i+1)%4],s) for i,s in enumerate((1,1,2,1))]
    audit_reduction(orbit,spaces,both,piv,data['degrees'][:])
    m=[q[1] for q in both]
    # At D=1, replacing u by D u only increases its source degree by 6.
    # Ranks of the degree-d source filtration recover graded kernel ranks.
    for i,space in enumerate(spaces):
        deg=space.deg[:] if i else data['degrees'][:]
        def filtered(d):
            return r.rank([z for z,k in zip(both[i][0],deg) if k<=d and (d-k)%6==0])
        qc={d:filtered(d)-filtered(d-6) for d in sorted(set(deg))}
        qk={d:deg.count(d)-qc[d] for d in sorted(set(deg))}
        print("F0 corner",i,"kernel",{d:n for d,n in qk.items() if n},
              "complement",{d:n for d,n in qc.items() if n})
    for k in range(4):
        assert all(not r.apply(m[k],x) for x in m[k-1])
    a=spaces[0]
    mask=((1<<a.T)-1)^(1<<piv)
    restrict=[x & mask for i,x in enumerate(a.gram) if i!=piv]
    reduced0=[z for i,z in enumerate(m[0]) if i!=piv]
    reduced3=[r.apply(a.gram,z)&mask for z in m[3]]
    ranks=[r.rank(z) for z in m]
    # Replace u by D*u for F0. In degree 1 this is the only line in the
    # radical. There are no E times degree -5 corrections in F0.
    src=[k for k,d in enumerate(data['degrees']) if d==1]
    target_degree=[a.deg[i] for i in range(a.T) if i!=piv]
    restricted_cols=[a.gram[i]&mask if i!=piv else 0 for i in range(a.T)]
    assert data['degrees'][piv]==1 and -5 not in data['degrees']
    assert r.rank([restricted_cols[i] for i in src])==len(src)-1
    assert all(d!=-5 for d in target_degree)
    img=both[0][1][piv]
    nonzero=[i for i in range(spaces[1].T) if (img>>i)&1]
    assert nonzero and all(spaces[1].deg[i]==-4 for i in nonzero)
    assert img==both[0][0][piv]
    print("degree 1 restriction",len(src),"rank",r.rank([restricted_cols[i] for i in src]),
          "u_-5 nonzero target basis indices",nonzero)
    print("restricted Gram and incident ranks",r.rank(restrict),r.rank(reduced0),r.rank(reduced3))
    assert ranks==[108,60,12,72] and all(spaces[i].T==ranks[i]+ranks[i-1] for i in range(4))
    print("F1 ranks",ranks,"H",[x.T-ranks[i]-ranks[i-1] for i,x in enumerate(spaces)])
    for i,space in enumerate(spaces):
        H={}
        for degree,count in sorted(Counter(space.deg).items()):
            out=r.rank([z for z,d in zip(m[i],space.deg) if d==degree])
            mk=sum(1<<k for k,d in enumerate(space.deg) if d==degree)
            inc=r.rank([z&mk for z in m[i-1]])
            if count!=inc+out:H[degree]=count-inc-out
        print("F1 H",i,H)

if __name__=="__main__":
    name="C28#2(Td)"
    data=next(d[name] for line in Path('witnesses.jsonl').read_text().splitlines() if name in (d:=json.loads(line)))
    adj=j.BENCHMARKS[name][-1]
    w,nid=j.make_web_from_ccw(adj)
    td=j.enumerate_tait_web(w)
    vecs=j.get_1step_foams(w,nid,td,KR)
    assert choose(vecs,180)==data['basis']
    B=[vecs[i][1] for i in data['basis']]
    u=data['u'][0]
    q=[0]*180
    for k,poly in u["q"].items():
        for a,b,c in poly:
            if a==b==0:q[int(k)]^=1
    assert q[u["pivot"]]==1
    B[u["pivot"]]=[dot(q,x) for x in zip(*B)]
    for e in (3,4):solve_at(e,adj,data,w,td,B)
