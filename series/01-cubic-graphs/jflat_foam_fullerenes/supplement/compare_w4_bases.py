"""Compare independently constructed E-lattices and all four maps.
Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
Run native_w4.py and witnesses.py first and build ./jflat.
"""
from contextlib import redirect_stdout
from io import StringIO
from unittest.mock import patch
from pathlib import Path
import json
import native_w4 as n
import polynomial_maps
import check_rows as r
from match_w4 import maps
from probe_w4 import solve_at,KR,choose,j,dot

def web_edges():
    return {e:tuple(i for i,row in enumerate(n.WEB) if e in row) for e in range(1,43)}

def neighbors():
    edges=web_edges()
    return [tuple(sum(edges[e])-i for e in row) for i,row in enumerate(n.WEB)]

def identify(graph,eid):
    # Preserve the cyclic orders, or reverse all of them.
    ids=r.edges(dict(enumerate(graph)))
    hits=[(s,p) for s,p in maps(neighbors(),graph)
          if tuple(sorted((p[1],p[2])))==ids[eid]]
    assert len(hits)==1
    return hits[0]

def submitted(data,eid):
    adj=j.BENCHMARKS['C28#2(Td)'][-1]
    g=dict(enumerate(adj))
    web,nid=j.make_web_from_ccw(adj)
    td=j.enumerate_tait_web(web)
    vecs=j.get_1step_foams(web,nid,td,KR)
    assert choose(vecs,180)==data['basis'] and KR==n.POINTS[1]
    B=[vecs[i][1] for i in data['basis']]
    u=data['u'][0]
    q=[0]*180
    for name,poly in u['q'].items():
        for a,b,c in poly:
            if not a and not b:
                assert c == 0
                q[int(name)]^=1
    assert q[112]==1 and u['pivot']==112
    assert [i for i,v in enumerate(q) if v] == [112,113,118,124,125,126,127]
    assert all(data['degrees'][i] == 1 for i,v in enumerate(q) if v)
    B[112]=[dot(q,x) for x in zip(*B)]
    # Record the corner bases and E=1 columns from the submitted I-H
    # calculation with engine exports. At E=1 multiplying u by E has
    # no effect. Restore its raw degree below.
    seen=[]
    original=r.differential
    def capture(x,y,s):
        high,low=original(x,y,s)
        seen.append((x,high))
        return high,low
    with patch.object(r,'differential',capture),redirect_stdout(StringIO()):
        solve_at(eid,adj,data,web,td,B)
    assert len(seen)==4
    sign,p=identify(adj,eid)
    labels={tuple(sorted((p[a],p[b]))):e for e,(a,b) in web_edges().items()}
    u,v=r.edges(g)[eid]
    legs=[]
    for x,y in ((u,v),(v,u)):
        for d in (1,2):
            legs.append((x,g[x][(g[x].index(y)+d)%3]))
    outer=[z for z in r.edges(g) if not set(z)&{u,v}]
    order=[labels[tuple(sorted(z))] for z in legs+outer]
    assert sorted(order)==[i for i in range(1,43) if i!=4]
    degs=[x.deg[:] for x,_ in seen]
    degs[0]=data['degrees'][:]
    vec=[]
    for k,(x,_) in enumerate(seen):
        perm=[]
        for c in n.paint(n.square()[k]):
            ext,rest=n.ports(c,k)
            names=dict(enumerate(c))
            names.update(dict(zip((1,12,13,5),ext)))
            perm.append(x.rows[tuple(names[i] for i in order)])
        assert sorted(perm)==list(range(x.T))
        vec.append([bytes((0,*KR)[row[i]] for i in perm) for row in x.basis])
    return sign,[p[i] for i in range(28)],degs,vec,[v for x,v in seen]

def change(src,dst,da,db):
    G=n.pairing(dst,dst)
    piv,null=n.eliminate(G)
    assert not null
    ans=[n.solve(piv,c) for c in n.pairing(src,dst)]
    assert all(n.lin(dst,c)==s for c,s in zip(ans,src))
    low=n.restrict(ans,da,db,0)
    assert n.rank(low)==n.rank(ans)==len(ans)
    return ans,low

def main():
    name='C28#2(Td)'
    data=next(obj[name] for row in Path('witnesses.jsonl').read_text().splitlines()
              if name in (obj:=json.loads(row)))
    cert=json.loads(Path('native_w4.json').read_text())
    native=[[bytes.fromhex(v) for v in A] for A in cert['columns']]
    ds=cert['degrees']
    C=cert['maps']
    result={}
    for edge in (3,4):
        sign,perm,dt,I,D=submitted(data,edge)
        assert sign == {3:-1, 4:1}[edge]
        X=[]
        inverse=[]
        Y=[]
        for k in range(4):
            x,l=change(native[k],I[k],ds[k],dt[k])
            y,m=change(I[k],native[k],dt[k],ds[k])
            unit=[1<<i for i in range(len(x))]
            assert [n.combine(y,a) for a in x]==unit
            assert [n.combine(m,a) for a in l]==unit
            X.append(x)
            inverse.append(y)
            Y.append(l)
        polynomial_maps.verify(edge,cert,dt,[n.pairing(v,v) for v in I],D,X,inverse)
        for k,s in enumerate(n.SHIFT):
            j1=(k+1)%4
            assert [n.combine(X[j1],c) for c in C[k]]==[n.combine(D[k],c) for c in X[k]]
            cz=n.restrict(C[k],ds[k],ds[j1],s)
            dz=n.restrict(D[k],dt[k],dt[j1],s)
            assert [n.combine(Y[j1],c) for c in cz]==[n.combine(dz,c) for c in Y[k]]
        for d,index in ((1,112),(5,178)):
            assert Y[0][cert['radical'][str(d)]]==1<<index
        block=[list(n.support(Y[3][i])) for i in cert['minor']['sources']]
        assert cert['minor']['sources']==[40,41,42,43]
        assert block == {3:[[43],[40,41],[40,42,43],[42,43]],
                         4:[[40,41],[40],[43],[42,43]]}[edge]
        assert all(set(v)<=set(range(40,44)) for v in block)
        raw=n.restrict(D[3],dt[3],dt[0],1)
        assert raw[81]==1<<178
        print('engine edge',edge,'sign',sign,'four graded bases and maps agree',
              'degree-zero change',block,'generic d3[81]',list(n.support(D[3][81])))
        result[edge]=dict(orientation=sign,vertex_map=perm,source_change=block,
           generic81=list(n.support(D[3][81])),native_to_engine=X,at_zero=Y,engine_degrees=dt)
    with open('basis_changes.json','x') as out:
        json.dump(result,out,separators=(',',':'))
        out.write('\n')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    main()
