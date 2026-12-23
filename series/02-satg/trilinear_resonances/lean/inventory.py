"""Collect each named declaration and the checked Pólya–Vinogradov input.
Run with a path to the Lean source directory and an output directory.
KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz · 23 December 2026
"""
from pathlib import Path
import csv, re, sys
def declarations(root):
    names={}
    for src in sorted((root/'SATG').glob('*.lean')):
        ns=[]
        for i,line in enumerate(src.read_text().splitlines(),1):
            if line.startswith('namespace '):
                ns.append(line.split()[1])
            if line.startswith('end '):
                assert ns.pop()==line.split()[1],(src,i)
            m=re.match(r'^(?:@\[[^\]]+\] )?(?:scoped )?(?:noncomputable )?(lemma|theorem|def|structure|abbrev|instance)\s+([^\s:{(]+)',line)
            if not m: continue
            kind,n=m.groups()
            name='.'.join(ns+[n])
            assert name not in names,name
            names[name]=(kind,str(src.relative_to(root)),i)
    pv='CslibFrontier/Foundations/NumberTheory/PolyaVinogradov.lean'
    idx=next(i for i,l in enumerate((root/pv).read_text().splitlines(),1) if re.search(r'\btheorem norm_sum_Icc_le\b',l))
    names['Cslib.ForMathlib.NumberTheory.PolyaVinogradov.norm_sum_Icc_le']=('theorem',pv,idx)
    return names

def generate(root,out):
    names=declarations(root)
    out.mkdir(parents=True,exist_ok=True)
    query=['import SATG.Main','','set_option pp.universes true','set_option pp.fullNames true',
           'set_option pp.proofs false','set_option pp.maxSteps 1000000','set_option format.width 125','']
    with (out/'sources.tsv').open('w',newline='') as fp:
        writer=csv.writer(fp,delimiter='\t',lineterminator='\n')
        writer.writerow(['declaration','kind','source','line','query'])
        for name,(kind,src,i) in names.items():
            writer.writerow([name,kind,src,i,len(query)+1])
            query+=['#print axioms '+name,'#check @'+name]
            if kind in ('abbrev','def','structure'):query+=['#print '+name]
    (out/'AllDeclarations.lean').write_text('\n'.join(query)+'\n')
    print(len(names),'declarations',sum(k in ('lemma','theorem') for k,_,_ in names.values()),'theorems including PV')
    for s in sorted(root.rglob('*.lean')):
        if '.lake' in s.parts: continue
        text=s.read_text()
        if re.search(r'\b(?:sorry|sorryAx|admit|native_decide|ofReduceBool|ofReduceNat|implemented_by|extern|unsafe|trustCompiler|run_tac|run_cmd)\b|^\s*(?:axiom|constant|opaque)\s+',text,re.M):
            raise ValueError(s)
    print('source scan passed')
def index(out,log):
    rows=list(csv.DictReader((out/'sources.tsv').open(),delimiter='\t'))
    txt=log.read_text().splitlines()
    marks=[]
    for i,line in enumerate(txt):
        m=re.match(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",line)
        if m: marks.append((i,m[1]))
    assert not any('error:' in line or 'error(' in line or 'sorryAx' in line for line in txt)
    assert len(marks)==len(rows),(len(marks),len(rows))
    with (out/'declarations.tsv').open('w',newline='') as fp:
        w=csv.writer(fp,delimiter='\t',lineterminator='\n')
        w.writerow(list(rows[0])+['first_log_line','last_log_line','transitive_axioms','type_and_definition'])
        for j,(i,name) in enumerate(marks):
            r=rows[j]
            assert r['declaration']==name,(r,name)
            end=marks[j+1][0] if j+1<len(marks) else len(txt)
            block='\n'.join(txt[i:end])
            ax=re.match(r"^'[^']+' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*",block)
            assert ax,name
            used=re.sub(r'\.\{[^{}]*\}', '', ax[1] or '').replace('\n',' ')
            assert not used or set(x.strip() for x in used.split(',')) <= {'propext','Classical.choice','Quot.sound'},(name,used)
            typ=block[ax.end():].strip()
            assert name in typ and 'sorryAx' not in typ and 'error:' not in typ, (name,typ[:200])
            w.writerow(list(r.values())+[i+1,end,used,' '.join(typ.split())])
    print(len(rows),'ordered axiom and type records checked')
if __name__=='__main__':
    if sys.argv[1]=='index':index(Path(sys.argv[2]),Path(sys.argv[3]))
    else: generate(Path(sys.argv[1]),Path(sys.argv[2]))
