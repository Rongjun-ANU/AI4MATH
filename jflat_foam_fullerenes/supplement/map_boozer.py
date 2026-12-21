"""Inspect the saved W4 run in Boozer's public notebook without evaluating it.
Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import re
import sys
import closed_w4 as f

def polynomial(raw):
    """Parse only the printed Laurent monomials. Do not interpret notebook code."""
    text = ''.join(raw.split())
    assert text
    result = Counter()
    # In the saved output a power below -1 uses parentheses, e.g. q^(-4).
    for token in re.split(r'(?<!\()(?=[+-])', text):
        sign = -1 if token.startswith('-') else 1
        term = token[1:] if token.startswith(('+', '-')) else token
        if term.isdecimal():
            coefficient, degree = int(term), 0
        elif term.endswith('/q') and term[:-2].isdecimal():
            coefficient, degree = int(term[:-2]), -1
        else:
            m = re.fullmatch(r'(\d*)q(?:\^(?:\((-?\d+)\)|(\d+)))?', term)
            assert m, (raw, token)
            coefficient, degree = int(m[1] or 1), int(m[2] or m[3] or 1)
        result[degree] += sign * coefficient
    return result


def shift(p, amount):
    return Counter({degree + amount: value for degree, value in p.items() if value})


def saved_fields(lines, start, end):
    # Inclusive line ranges refer to the pinned, digest-checked notebook.
    text = ''.join(lines[start-1:end]).replace('\\', '').replace('$CellContext'+chr(96), '')
    pairs = re.findall(r'SequenceForm\[\s*\d+, " ", "([^"]+)" ->\s*([^\]]+)\]', text)
    assert len(pairs) == len(dict(pairs))
    return {k: v.strip() for k, v in pairs}


def compare_saved(s, flat):
    """Compare the two Gram calculations, all four arrows and Table 1."""
    from check_kernel_split import KERNEL, COMPLEMENT, D
    def indices(n):
        match = re.search(r'genlst'+str(n)+r'=\{([\d,]+)\}', flat)
        numbers = [int(k) for k in match[1].split(',')]
        assert len(set(numbers)) == len(numbers) == n and min(numbers) == 1
        return numbers

    assert indices(180) == indices(178) + [1201, 1202]
    # EvalPID specializes the third elementary symmetric function to x.
    # SmithForm renames that same parameter t in the printed diagonals.
    assert r'{s1\[Rule]0,s2\[Rule]0,s3\[Rule]x}' in flat.split('EvalPID[foam1_',1)[1][:160]
    assert r'B=A/.x\[Rule]t' in flat.split('SmithForm[A_]',1)[1][:200]
    for name, size in [('L0E0',178), ('L0',180)]:
        assert f'foamlst{name}=Map[Function[n,foamlst1[[n]]],genlst{size}]' in flat
        assert f'GetMatrixPID[foamlst{name},foamlst{name}]' in flat
    assert 'qrankL0k-qrankL0E0k' in flat and 'qrankL0c-qrankL0E0c' in flat
    # K1 columns already include the degree-one zip. Homology divides by q.
    k1 = flat.split('{qrankK1,qrankK1k,qrankK1c}=', 1)[1].split(';', 1)[0]
    assert k1.endswith('/.sublst)/q') and 'in1qrank' in k1
    print('The 180 list appends indices 1201 and 1202 to the 178 list.')
    lines = s.splitlines()
    rows, ranks = {}, {}
    for name, start, end, rank, nullity, nonunits in [
        ('Gram180',22124,22305,180,0,[1,5]),
        ('Gram178',22331,22509,178,0,[]),
        ('L0E0',22536,22726,178,70,[1]),
        ('L0',22727,22920,180,72,[1]),
        ('L1',22921,23104,168,108,[]),
        ('K0',23105,23262,72,60,[]),
        ('K1',23263,23440,84,12,[5]),
    ]:
        fields = saved_fields(lines, start, end)
        total, kernel, complement = [polynomial(fields[k]) for k in ('inqrank','in0qrank','in1qrank')]
        assert all(v >= 0 for p in (total,kernel,complement) for v in p.values())
        assert total == kernel + complement
        assert (sum(total.values()), sum(kernel.values())) == (rank, nullity)
        assert tuple(int(fields[k]) for k in ('inrank','in0rank','in1rank')) == (rank,nullity,rank-nullity)
        assert polynomial(fields['in1E']) == Counter(nonunits)
        diagonal = fields['B'].strip('{}').replace(' ','').split(',')
        assert len(diagonal) == rank - nullity and set(diagonal) <= {'1','t'}
        assert diagonal.count('t') == len(nonunits)
        ranks[name] = diagonal.count('1')
        rows[name] = tuple(shift(p, -1 if name == 'K1' else 0) for p in (total,kernel,complement))
        print(name, 'columns', rank, 'nullity', nullity, 'rank at zero', ranks[name],
              'nonunit source degrees', [k - (name == 'K1') for k in nonunits])

    assert rows['Gram180'][0] == rows['L0'][0] and rows['Gram178'][0] == rows['L0E0'][0]
    assert ranks['Gram178'] == ranks['Gram180'] == 178
    # Read the degree-one counts used after Proposition 5.4 from each run.
    # The geometric interpretation of the recorded columns is a hypothesis.
    for name, size, generators, cycles in [('L0E0',178,19,3), ('L0',180,20,4)]:
        total, kernel, _ = rows[name]
        assert min(total) == -6 and total[-5] == 0
        assert (total[1], kernel[1]) == (generators, cycles)
        print('Saved list', size, 'degree-one generators', total[1], 'kernel multiplicity', kernel[1])
    assert sum(k*v for k,v in rows['L0'][0].items()) == 6
    assert rows['L0'][1] == rows['L0E0'][1] + Counter([1,5])
    assert rows['L0'][2] == rows['L0E0'][2]
    print('The saved kernel ranks differ by q + q^5. The complement ranks coincide.')
    corners = ('L0','L1','K0','K1')
    assert tuple(ranks[k] for k in corners) == (107,60,12,71)
    output = saved_fields(lines, 23440, 23494)
    assert set(output) == {f'H({k})' for k in corners}
    for j,name in enumerate(corners):
        _, kernel, complement = rows[name]
        assert kernel == Counter(dict(zip(D,KERNEL[j],strict=True)))
        assert complement == Counter(dict(zip(D,COMPLEMENT[j],strict=True)))
        # Printed H expressions are formal differences before specialization.
        factor = 'q^2' if name == 'K1' else 'q'
        assert f'Simplify[qrank{name}k-{factor}*qrank{corners[j-1]}c]' in flat
        difference = kernel.copy()
        difference.subtract(shift(rows[corners[j-1]][2], (1,1,1,2)[j]))
        assert difference == polynomial(output[f'H({name})'])
    assert rows['K1'][1][0] == 0 and rows['K1'][2][0] == 4
    assert polynomial(output['H(L1)']) == Counter({-4:1, 2:-1})
    print('All eight Table 1 coefficient lists and all four formal differences agree.')


def main(path):
    data = Path(path).read_bytes()
    assert sha256(data).hexdigest() == 'dc0fcb64cba44cedfda9da8ae871b6e05f9dbbd5a73529eb66115107e2fed179'
    s = data.decode('utf-8')
    bodies = [m[1].replace('\\\n','') for m in re.finditer(
        r'Cell\[BoxData\[(.*?)\],\s*"Input"',s,re.S)]
    flat = '\n'.join(''.join(re.findall(r'"((?:[^"\\]|\\.)*)"',b)) for b in bodies)
    flat = re.sub(r'\s+','',flat)
    web = flat.split('webpaper4:=',1)[1].split('Tait[webpaper4]',1)[0]
    edges = {int(k):(int(u),int(v)) for k,u,v in re.findall(
        r'\{e(\d+),\{v(\d+),v(\d+)\}\}',web)}
    faces = {int(k):[int(t) for t in re.findall(r'e(\d+)',row)]
             for k,row in re.findall(r'\{f(\d+),\{(e[\de,]+)\}\}',web)}
    assert len(edges)==42 and len(faces)==15 and edges[4]==(2,3)
    import native_w4 as native
    assert {e:tuple(i+1 for i,row in enumerate(native.WEB) if e in row)
            for e in range(1,43)}=={e:tuple(sorted(v)) for e,v in edges.items()}
    fsets={frozenset(y) for x,y,z in native.faces(native.WEB)}
    assert len(fsets)==16 and {frozenset(r) for r in faces.values()} < fsets
    print('All 42 edge labels and 15 listed notebook faces agree with native_w4.py')
    adj = {i:set() for i in range(1,29)}
    for u,v in edges.values():
        adj[u].add(v)
        adj[v].add(u)
    target = {frozenset(tuple(sorted((x//3,f.MATE[x]//3))) for x in face)
              for face in f.faces(f.ROWS,f.MATE)}
    def extend(p):
        if len(p)==28:
            def image(k):
                return tuple(sorted(p[v] for v in edges[k]))
            fs = {frozenset(map(image,face)) for face in faces.values()}
            assert len(fs)==15 and fs < target
            if image(4)==f.MARK:
                yield [p[i] for i in range(1,29)]
            return
        u = min(adj.keys()-p.keys(),key=lambda i:(-len(adj[i]&p.keys()),i))
        avail = set(range(28))-set(p.values())
        for j in adj[u]&p.keys():
            avail.intersection_update(f.G[p[j]])
        for v in sorted(avail):
            yield from extend({**p,u:v})
    maps = list(extend({}))
    assert len(maps)==1
    m = maps[0]
    print('notebook v1..v28 -> closed_w4.py:',m)
    print('e4 ->',(m[1],m[2]))
    # The two faces through e4 determine the two pairs which BordZip splices.
    sides = [(row[row.index(4)-1],row[(row.index(4)+1)%len(row)])
             for row in faces.values() if 4 in row]
    old = set(f.MARK)
    pairs = {tuple(sorted(m[v-1] for k in side for v in edges[k] if m[v-1] not in old))
             for side in sides}
    _,mate,_ = f.smooth(f.MARK)
    assert pairs=={tuple(sorted((a//3,b//3))) for a,b in mate.items() if f.MATE[a]!=b}
    print('e4 adjacent edge pairs',sides,'new ends',sorted(pairs))
    for t in ['Homology[webpaper4,e4,foamlstL0,foamlstL0E0]',
              'foamlstL0K1=FullExtendFoamLst[BordZip[ered,L0]]',
              'A=GetMatrixPID[foamlstL0,foamlstL0K1]',
              'sublst=FindQDims[A,foamlstL0,foamlstL0K1]']:
        assert t in flat, t
    compare_saved(s, flat)
    print('Read saved cells only. No Mathematica evaluation.')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    main(sys.argv[1])
