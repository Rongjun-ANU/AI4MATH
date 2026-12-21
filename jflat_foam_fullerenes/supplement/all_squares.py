"""Rebuild every resolved square in reversed coordinates.
Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
Uses the engine for the graphs and corner bases. The differentials are
constructed, lifted to homogeneous binary columns, and composed in Python.
Use the supplied round9_edges.tsv from lean/data.
"""
import csv
from collections import Counter
from pathlib import Path
import check_rows as c

def at_degree(src,mat,deg):
    # An entry in row k of column i is E^((a_i + shift - b_k)/6).
    # c.differential checks divisibility and nonnegativity before truncation.
    outgoing=c.rank([x for x,d in zip(mat[0],src.deg) if d==deg])
    indices=sum(1<<i for i,d in enumerate(src.deg) if d==deg)
    incoming=c.rank([x&indices for x in mat[1]])
    h=src.deg.count(deg)-outgoing-incoming
    assert h>=0
    return h

def test(row):
    n=int(row['label'][1:3])
    t=int(row['T'])
    e=int(row['edge_id'])
    g=c.build(n,t,e)
    ds=[c.differential(g[i],g[(i+1)%4],s) for i,s in enumerate((1,1,2,1))]
    values=lambda name:list(map(int,row[name].split()))
    assert [x.T for x in g]==values('dimensions')
    results=[]
    for k,field in enumerate(('ranks_generic','ranks_at_zero')):
        mat=[d[k] for d in ds]
        rank=[c.rank(x) for x in mat]
        assert rank==values(field)
        for i in range(4):
            assert all(c.apply(mat[i],v)==0 for v in mat[i-1])
        h=[x.T-rank[i]-rank[i-1] for i,x in enumerate(g)]
        assert h==(values('H_at_zero') if k else [0]*4)
        if k:
            for i,space in enumerate(g):
                hd={d:at_degree(space,(mat[i],mat[i-1]),d)
                    for d in sorted(set(space.deg))}
                assert sum(hd.values())==h[i]
                results.append(' '.join(f'{d}:{m}' for d,m in hd.items() if m) or '0')
    return [row['label'],t,e,*[x.kind for x in g],*results]

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions')
    inputs=[x for x in csv.DictReader(Path('round9_edges.tsv').open(),delimiter='\t') if x['status']=='resolved']
    assert len(inputs)==203
    inputs.sort(key=lambda x:x['label']!='C36#14')
    rows=[]
    for x in inputs:
        rows.append(test(x))
        print('checked',len(rows),*rows[-1],flush=True)
    profiles=Counter(tuple(row[-4:]) for row in rows)
    assert profiles=={('0','0','0','0'):142,('0','3:1 4:1','-2:1 -1:1 0:1 1:1','-4:1 -3:1'):49,
                      ('-4:1 -3:1','0','3:1 4:1','-1:1 0:1 1:1 2:1'):10,
                      ('3:1 4:1','-2:1 -1:1 0:1 1:1','-5:1 -4:1','0'):2}
    rows=rows[6:]+rows[:6]
    with Path('graded_squares.tsv').open('x',newline='') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow('graph T edge L0 L1 K0 K1 H0 H1 H2 H3'.split())
        w.writerows(rows)
    print('verified',len(rows),'graded profiles',Counter(tuple(row[-4:]) for row in rows))
