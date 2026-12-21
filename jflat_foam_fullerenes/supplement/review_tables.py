"""Check manuscript tables and regenerate the planar and edge manifests.
Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
Run via census.sh in a new working directory.
"""
import csv
import re
import subprocess
from collections import Counter
from pathlib import Path
from match_w4 import maps
from verify_jflat_theorems import make_web_from_ccw

def write(filename,header,data):
    with Path(filename).open('x',encoding='ascii',newline='') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(header.split())
        w.writerows(data)

def table_rows(label):
    tex=Path('jflat_foam_fullerenes.tex').read_text()
    marker=r'\label{tab:'+label+'}'
    assert tex.count(marker)==1
    table=tex.split(marker)[1].split(r'\end{table}')[0]
    return [row.strip() for row in table.splitlines()
            if row.strip().startswith('$C_') and '&' in row]

def squares():
    records={}
    counts={}
    raw=Path('squares.out').read_text().splitlines()
    assert sum(line.startswith('SQUARE C36#14 T=888 ') for line in raw)==1
    eligible=False
    for s in raw:
        if s.startswith('SQUARE'):
            label=s.split()[1]
            n=int(label[1:3])
            t=int(s.split()[2].split('=')[1])
            eligible=t==int(s.split()[3].split('=')[1])
            if eligible:
                assert (n,t,label) not in records
                records[n,t,label]={}
        if not eligible:continue
        if 'resolved=' in s:
            counts[n,t,label]=tuple(map(int,re.search(r'resolved=(\d+)/(\d+)',s).groups()))
        if ' edge=' not in s:continue
        e=int(re.search(r'edge=(\d+)',s)[1])
        a,b,c,h=[tuple(map(int,g.split(','))) for g in re.findall(r'(?:T|gen|E0|H)=\(([\d,]+)\)',s)]
        assert all(a[i]==b[i]+b[i-1] and a[i]-c[i]-c[i-1]==h[i] for i in range(4))
        piv=s.split('piv=')[1].split(' H=')[0]
        assert e not in records[n,t,label]
        records[n,t,label][e]=(a,b,c,h,piv)
    # Use the planar census as the authority on scope, independently of the
    # hard-coded square driver. C36#14 is the only N=36 graph with T=888.
    with Path('round9_planar.tsv').open() as f:
        rows=list(csv.DictReader(f,delimiter='\t'))
    census=[r for r in rows if re.fullmatch(r'C\d+#\d+',r['graph']) and int(r['graph'][1:3])<=36]
    expected={(int(r['graph'][1:3]),int(r['T']),r['graph']) for r in census if int(r['deficit'])==0}
    assert len(census)==35 and len(expected)==9 and expected==set(records)
    assert all(sum(int(r['graph'][1:3])==n and int(r['T'])==t for r in census)==1
               for n,t,label in expected)
    results=[]
    profiles=Counter()
    for key,rec in records.items():
        n,t,label=key
        graph=[list(map(int,s.split())) for s in subprocess.check_output(
            ['./jflat','export_basis',str(n),str(t)],text=True).splitlines()]
        w,_=make_web_from_ccw(graph)
        eids={tuple(sorted(e)):i for i,e in w.endpoints.items()}
        aut=[p for sign,p in maps(graph,graph) if sign==1]
        reps={i for (u,v),i in eids.items()
              if i==min(eids[tuple(sorted((p[u],p[v])))] for p in aut)}
        assert set(rec)<=reps and counts[key]==(len(rec),len(reps))
        print(label,len(rec),len(reps))
        for e in sorted(reps):
            row=[label,t,e,*w.endpoints[e]]
            if e in rec:
                a,b,c,h,piv=rec[e]
                profiles[h]+=1
                row+=['resolved',*[' '.join(map(str,v)) for v in (a,b,c,h)],piv]
            else:row+=['unresolved','','','','','']
            results.append(row)
    print('profiles',profiles)
    assert profiles=={(0,0,0,0):142,(0,2,4,2):49,(2,0,2,4):10,(2,4,2,0):2}
    assert len(results)==293 and sum(profiles.values())==203
    assert counts[36,888,'C36#14']==(6,10)
    assert set(records[36,888,'C36#14'])=={1,2,3,7,15,16}
    assert all(v[3]==(0,2,4,2) for v in records[36,888,'C36#14'].values())
    printed=table_rows('squares')
    assert len(printed)==11
    seen=set()
    mismatches=[]
    for i,line in enumerate(printed,1):
        t,e,a,c,h=re.findall(r'\$([(),\d]+)\$',line)
        name=line.split('&')[0].strip().strip('$').replace('{','').replace('}','').replace('_','').replace('\\','')
        assert (int(name[1:3]),int(t),name) in records
        assert (name,e) not in seen
        seen.add((name,e))
        predicted=tuple(tuple(map(int,x.strip("()").split(','))) for x in (a,c,h))
        corners,_,ranks,homology,_=records[int(name[1:3]),int(t),name][int(e)]
        measured=(corners,ranks,homology)
        if predicted!=measured:
            mismatches.append(i)
            print("Table 4 correction",i,t,e,measured)
    assert not mismatches
    print("All eleven Table 4 rows agree with the new C++ output.")
    write('round9_edges.tsv','label T edge_id u v status dimensions ranks_generic ranks_at_zero H_at_zero pivots',results)

def heptagons():
    from verify_jflat_theorems import ih_move,enumerate_tait_web
    for n,T,e,t,h in [(32,264,7,288,1),(34,384,15,390,1),
                       (36,552,23,588,1),(36,552,25,552,2)]:
        graph=[list(map(int,s.split())) for s in subprocess.check_output(
            ['./jflat','export_basis',str(n),str(T)],text=True).splitlines()]
        w,_=make_web_from_ccw(graph)
        v,_=ih_move(w,e)
        faces=Counter(map(len,v.faces()))
        assert faces=={5:12+h,6:n//2-10-2*h,7:h}
        assert len(enumerate_tait_web(v)[1])==t
        # An edge plus its shortest alternate path gives a shortest cycle
        # through the edge. This checks nonfacial short cycles as well.
        lengths=[]
        for omit,(a,b) in v.endpoints.items():
            d={a:0}
            queue=[a]
            for u in queue:
                for k in v.adj[u]:
                    if k==omit:continue
                    x=v.other(k,u)
                    if x not in d:
                        d[x]=d[u]+1
                        queue.append(x)
            assert len(d)==n
            lengths.append(1+d[b])
        assert min(lengths)==5
        print("parent, IH, T, faces, girth",(n,T),e,t,faces,min(lengths))

def planar():
    heptagons()
    graph={}
    for filename,mode,limit in [('planar','sweep',0),('lifts','batch_file',10),
                                ('tube','tube',100),('extra','extra107',15)]:
        for s in Path(filename+'.out').read_text().splitlines():
            if ' | T=' not in s:continue
            key=s.split()[0]
            if filename=='lifts' and key.startswith('C40'):mode,limit='c40_big',100
            T=int(re.search(r'T=\s*(\d+)',s)[1])
            ell=[int(x) for x in re.findall(r'-step=\s*(\d+)',s)]
            diff=re.findall(r'\{([^}]*)\}',s)
            assert len(ell)==len(diff)
            r=[x+sum(int(y.split(':')[1]) for y in ds.split(',') if y) for x,ds in zip(ell,diff)]
            if key in graph:assert graph[key][3:6]==[T,ell[0],r[0]] and filename=='lifts'
            d=T-ell[-1]
            if d==0:assert 'ZERO DROP' in s
            elif r[-1]==T:assert s.split('SNF=')[1].split()[0]==str(d)+'*E^1'
            else:assert 'RANK_DEFICIENT' in s
            # Since lq[d] = lq[-d], sum of basis degrees equals
            # sum(d * diff[d]). A homogeneous determinant of degree 2S
            # has E-valuation S/3. A deficit d needs at least d powers.
            S=sum(int(k)*int(v) for k,v in re.findall(r'(-?\d+):(-?\d+)',diff[-1]))
            if r[-1]==T:assert S==3*d,(key,S,d)
            graph[key]=[key,mode,limit,T,ell[0],r[0],ell[-1],r[-1],S,d]
    assert len(graph)==107 and all(row[3]==row[7] for row in graph.values())
    assert sum(row[-1]==0 for row in graph.values())==17
    # Read all family histograms from Table 1, no reliance on subtotal cancellation.
    families=table_rows('fullerene-summary')
    assert len(families) == 8
    for i,n in enumerate((28,30,32,34,36,38,40),1):
        cells=families[i-1].replace(' ','').replace('\\,','').split('&')
        subset=[row for k,row in graph.items() if re.fullmatch(r'C\d+#\d+',k)
                and (int(k[1:3])<=28 if n==28 else int(k[1:3])==n)]
        count,z,nz=[int(c.strip("$")) for c in cells[1:4]]
        hist={int(a):int(b) for a,b in re.findall(r'(\d+):(\d+)',cells[4])}
        if z:hist[0]=z
        assert count==len(subset)==z+nz and Counter(row[-1] for row in subset)==hist
        ts=[row[3] for row in subset]
        assert list(map(int,re.findall(r'\d+',cells[5])))==[min(ts),max(ts)]
        print('Table 1, family',i,'agrees')
    for n in range(20,42,2):
        rows=[x for k,x in graph.items() if re.fullmatch('C'+str(n)+r'#\d+',k)]
        if rows:print('C'+str(n),len(rows),Counter(x[-1] for x in rows))
    first=list(graph.values())[:92]
    assert all(re.fullmatch(r'C\d+#\d+',row[0]) for row in first)
    assert Counter(row[-1] for row in first if row[0].startswith('C38#'))=={0:1,2:7,4:8,6:1}
    assert Counter(row[-1] for row in first if row[0].startswith('C40#'))=={0:6,2:19,4:6,6:5,8:3,10:1}
    assert graph['Tube(6,4)'][3:8]==[6336,6176,6240,6312,6336]
    assert [graph[g][3:8] for g in ['C36#15','C38#16','C40#38','C40#39','C40#40']]==[
        [912,896,912,902,912],[912,898,912,908,912],[1536,1508,1524,1530,1536],
        [1608,1594,1602,1606,1608],[1680,1648,1668,1672,1680]]
    assert 2*(11**15-10**15)==6354496338831302>6*10**15
    # Compare Table 2 in manuscript order. Rows 5 and 6 run in the opposite order.
    names=['3C20','2C20','3C24','2C24','3C26_D3h','3C28_D2','3C28_Td','3C30_1','2C30_1','3C34_4']
    for label,line in zip(names,table_rows('connected-sums'),strict=True):
        row=graph['C20#_'+label]
        n,t,ell,d=[int(v) for v in re.findall(r'\$(\d+)\$',line)]
        assert n==20+int(label[2:4])-2*(label[0]=='3')
        assert row[3:8]==[t,0,0,ell,t] and row[-1]==d
        comp=label[1:4]
        index=2 if label.endswith('Td') else (4 if comp=='C34' else 1)
        x=graph[comp+'#'+str(index)]
        div=3 if label[0]=='2' else 6
        assert t*div==60*x[3]
        assert d*div==60*x[-1]+2*x[3]+(0 if div==3 else 6*x[-1])
        print('Table 2',label,t,ell,d)
    assert Counter(x[-1] for x in first)=={0:16,2:38,4:26,6:7,8:3,10:2}
    write('round9_planar.tsv','graph mode max_k2 T ell1 r1 ell_final r_final basis_degree_sum deficit',graph.values())

if __name__=="__main__":
    import sys
    if not __debug__:raise SystemExit("Assertions are required")
    if 'edges' not in sys.argv:planar()
    if 'planar' not in sys.argv:squares()
