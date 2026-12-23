"""Trace references in compiled proof terms and types. Read no hosted proof logs.
KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz · 23 December 2026.
"""
from pathlib import Path
import sys,csv,collections
base=Path(sys.argv[1])
root=Path(sys.argv[2])
def readtsv(file):
    with file.open(encoding='utf-8') as fp:
        return list(csv.DictReader(fp,delimiter='\t'))
def output(name,headers,rows):
    with (base/name).open('w',encoding='utf-8',newline='') as fp:
        writer=csv.writer(fp,delimiter='\t',lineterminator='\n')
        writer.writerow(headers)
        writer.writerows(rows)
names=readtsv(base/'declarations.tsv')
local={row['declaration']:row for row in names}
full={}
for i,r in enumerate((base/'logs/Dependencies.log').read_text().splitlines(),1):
    if not r.startswith("CONST\t"): continue
    _,m,n,*ds=r.split('\t')
    full.setdefault(n,[]).append((m,i,ds))
assert set(local)<=set(full),set(local)-set(full)
dupes={n for n,v in full.items() if len(v)>1 and n in local}
assert not dupes,dupes
def trace(n):
    todo=[n]
    seen=set()
    deps=set()
    ext=set()
    while todo:
        v=todo.pop()
        if v in seen: continue
        seen.add(v)
        for _,_,uses in full[v]:
            for dep in uses:
                if dep in local: deps.add(dep)
                elif dep in full: todo.append(dep)
                else: ext.add(dep)
    deps.discard(n)
    return deps,ext
graph={k:trace(k) for k in local}
def closure(n):
    seen=set()
    todo=[n]
    while todo:
        v=todo.pop()
        if v in seen: continue
        seen.add(v)
        todo.extend(graph[v][0]-seen)
    return seen
pv='Cslib.ForMathlib.NumberTheory.PolyaVinogradov.norm_sum_Icc_le'
cgl='SATG.CGLAllCasesStatement'
asym='SATG.CGLAsymptoticStatement'
rows=[]
for n,r in local.items():
    mods={m for m,_,_ in full[n]}
    expected=Path(r['source']).with_suffix('').as_posix().replace('/','.')
    assert expected in mods,(n,expected,mods)
    src=root/r['source']
    srcline=src.read_text().splitlines()[int(r['line'])-1]
    assert n.split('.')[-1] in srcline,(n,srcline)
    reach=closure(n)
    deps,ext=graph[n]
    rows.append([n,' '.join(sorted(mods)), ' '.join(f'logs/Dependencies.log:{i}' for _,i,_ in full[n]),
                 ' '.join(sorted(deps)),len(ext),len(reach)-1,
                 int(cgl in reach),int(asym in reach),int(pv in reach)])
output('dependencies.tsv',['name','modules','source_of_edges','direct_named_dependencies_through_auxiliaries',
      'other_references','reachable_named_count','all_cases_reachable','threshold_CGL_reachable','PV_reachable'],rows)
for n in ('sharp_magnitude_of_cgl','sharp_magnitude_M_of_cgl','common_character_stability_of_cgl',
          'common_character_stability_uniform_of_cgl','main_magnitude_and_stability_of_cgl',
          'main_magnitude_and_uniform_stability_of_cgl'):
    assert {cgl,pv}<=closure('SATG.Data.'+n),n
for n in ('Character.Q_lower_bound','second_dual','offDiagonal_eq_centred','centredDefect_mean_zero',
          'uncentred_obstruction_of_attained','critical_lower_bound','scaled_maximiser_log_example'):
    assert not {cgl,asym,pv}.intersection(closure('SATG.Data.'+n)),n
if asym in local:
    assert {asym,cgl,pv}<=closure('SATG.Data.paper_main')
    assert {asym,cgl}<=closure('SATG.Data.critical_window_of_cgl')
    assert asym not in closure('SATG.Data.critical_lower_bound')
    for n in ('scaled_sequence_obstruction','admissible_sequence','deficit_bound_at_maximiser',
              'leastPairEnergy_not_tendsto_zero','full_zero_consequences','completed_dual_zero_example'):
        assert not {cgl,asym,pv}.intersection(closure('SATG.Data.'+n)),n
print(len(local),'named declarations with compiled reference evidence.')
print('Duplicate named declarations:',sorted(dupes))
print('Magnitude and stability reach CGL and the checked interval theorem.')
print('Finite controls, scaling and the critical lower bound have no path to either analytic input.')
print('Edges are syntactic occurrences in types and bodies. An occurrence need not be logically essential.')
