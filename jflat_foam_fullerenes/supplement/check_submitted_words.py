"""Compare the verifier's nested W4 generator with the disk paths.
Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
Run after native_w4.py and compare_w4_bases.py. No source rewriting.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import json
import sys
import verify_jflat_theorems as v
import native_w4 as n
from compare_w4_bases import neighbors,web_edges
from match_w4 import maps

def observe():
    loc={}
    fn=v.verify_w4_closed_minor_and_twopoint
    def trace(frame,event,arg):
        if frame.f_code is fn.__code__:
            frame.f_trace_lines=False
            if event=='return':
                loc.update(frame.f_locals)
            return trace
    previous=sys.gettrace()
    try:
        sys.settrace(trace)
        fn()
    finally:
        sys.settrace(previous)
    return loc

def main():
    loc=observe()
    G=loc['G']
    assert loc['MARK']==(20,25)
    p,=[m for s,m in maps(neighbors(),G) if {m[1],m[2]}=={20,25}]
    native=n.paint(n.WEB)
    labels=web_edges()
    index=[3*p[a]+G[p[a]].index(p[b]) for a,b in (labels[k] for k in range(1,43))]
    submitted={(-1,)+tuple(c[u] for u in index):i for i,c in enumerate(loc['cols'])}
    perm=[submitted[c] for c in native]
    assert sorted(perm)==list(range(180))
    a=json.loads(Path('native_w4.json').read_text())
    b=json.loads(Path('basis_changes.json').read_text())
    basis=[bytes.fromhex(x) for x in a['columns'][0]]
    # Dot against the independently built basis by bit-slicing F4.
    def pack(z):
        assert set(z)<={0,1,59,58}
        return (sum((x&1)<<i for i,x in enumerate(z)),
                sum((x>>1&1)<<i for i,x in enumerate(z)))
    forms=list(map(pack,basis))
    inv,_=n.eliminate(a['gram'][0])
    def coordinate(vec):
        r,s=pack(vec)
        q=0
        for i,(u,w) in enumerate(forms):
            assert ((r&w)^(s&u)^(s&w)).bit_count()%2==0
            q|=(((r&u)^(s&w)).bit_count()%2)<<i
        return n.solve(inv,q)
    assert all(coordinate(z)==1<<i for i,z in enumerate(basis))
    used=[sum(map(len,x.values())) for x in loc['groups']]
    assert used==[3810,3810]
    assert loc['evaluated']==[4242,4242] and loc['wcount']==4242
    hist=Counter()
    zipped=[]
    all_images=[]
    degrees=[]
    for d in range(-6,7):
        for e in loc['EDGES']:
            for desc,entry in loc['generate'](e,d,loc['cols']):
                hist[d]+=1
                xy=[loc['vec64'](entry,x) for x in n.POINTS]
                assert all(len(z)==180 for z in xy)
                z=bytes(xy[1][i] for i in perm)
                c=coordinate(z)
                assert n.lin(basis,c)==z
                all_images.append(c)
                degrees.append(d)
                if d==1 and e==loc['MARK']:
                    assert 'Z'==desc['operations'][0][0]
                    zipped.append(c)
    assert sum(hist.values())==4242 and hist[3]+hist[5]==432
    n.restrict(all_images,degrees,a['degrees'][0],0)
    assert len(zipped)==4 and n.rank(zipped)==4
    assert [d['dots'] for d,_ in loc['inputs']]==[(0,0,2),(0,1,1),(1,0,1),(1,1,0)]
    assert [d['edge'] for d in loc['sel_testers']]==[(0,5),(0,5),(0,6),(0,6)]
    assert [d['dots'] for d in loc['sel_testers']]==[(0,0,1),(0,1,0)]*2
    assert [''.join(op[0] for op in z['operations']) for z in loc['sel_testers']]==[
        'ZTSTSTSBTTB']*2+['ZTTSTSTTSBB']*2
    assert all(''.join(op[0] for op in z['operations'])=='ZTSTSTSBTTB' for z,_ in loc['inputs'])
    degs=Counter()
    for ops,cs in loc['k1_leaves']:
        k=sum(op[0]=='B' for op in ops)
        for ds in product(*([range(2)]*k+[range(3)]*len(cs))):
            degs[2*sum(ds)-k-2*len(cs)]+=1
    assert degs==Counter(a['degrees'][3]) and sum(degs.values())==84 and degs[0]==4
    assert (len(loc['ii']),len(loc['jj']))==(30,49)
    sources=a['minor']['sources']
    piv,null=n.eliminate([a['maps'][3][i] for i in sources])
    assert not null
    to_native=[sum(1<<sources[k] for k in n.support(n.solve(piv,c))) for c in zipped]
    assert n.rank(to_native)==4
    print('words counted, evaluated per point, retained per point, reevaluated here',sum(hist.values()),loc['evaluated'],used,2*len(all_images))
    print('degree histogram',sorted(hist.items()))
    print('submitted zipped columns in native K1',list(map(lambda x:list(n.support(x)),to_native)))
    reference=[json.loads(line) for line in Path('w4_blocks.jsonl').read_text().splitlines()]
    for d in reference:
        e=d['edge']
        X=b[str(e)]['native_to_engine']
        indices=[n.combine(X[3],u) for u in to_native]
        assert all(set(n.support(c))<={40,41,42,43} for c in indices)
        mat=[sum(1<<i for i in d['d3'][str(k)]) if k in sources else 0 for k in range(84)]
        assert [n.combine(mat,u) for u in indices]==[n.combine(X[0],u) for u in zipped]
        print('engine edge',e,'K1 columns for the four submitted dot triples',
              [list(n.support(c)) for c in indices])
if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    main()
