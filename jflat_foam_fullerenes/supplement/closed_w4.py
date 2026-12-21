"""W4 closed-foam test. Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.

Python 3.10+ with assertions. No project imports or finite-field specialization.
Use the embedded graph in Boozer, arXiv:2304.07659, Figure 2. Generate half-foams
as explicit reduction words, glue pairs, sum over colorings and clear the three
pair-sum denominators exactly over F_2[X0,X1,X2].
"""
from itertools import product, permutations
from collections import Counter
from functools import lru_cache
import json

# CCW orders. Outer hexagon 0-5 clockwise from the top, next six radial
# neighbors 6-11, intervening vertices 12-17. Inner vertices 18-23 are
# attached to 12-17, junctions 24-26 to the center 27.
G = [
    (5,6,1),(7,2,0),(3,1,8),(2,9,4),(3,10,5),(4,11,0),(17,12,0),
    (13,1,12),(14,2,13),(3,14,15),(4,15,16),(16,17,5),(18,7,6),(8,7,19),
    (9,8,20),(9,21,10),(10,22,11),(11,23,6),(23,24,12),(20,13,24),(14,19,25),
    (15,25,22),(16,21,26),(26,18,17),(27,19,18),(21,20,27),(22,27,23),(25,24,26)
]
ROWS = tuple(tuple(range(3*i,3*i+3)) for i in range(len(G)))
MATE = {3*i+k:3*j+G[j].index(i) for i,row in enumerate(G) for k,j in enumerate(row)}
assert all(MATE[MATE[x]]==x for x in MATE)
EDGES = [(x//3,y//3) for x,y in MATE.items() if x<y]
MARK = (20,25)


def colorings():
    col = [-1]*len(MATE)
    def visit():
        def missing(row):
            return sum(col[d]<0 for d in row)
        row = min(ROWS,key=lambda row: missing(row) or 4)
        free = [d for d in row if col[d]<0]
        if not free:
            assert all({col[d] for d in r}=={0,1,2} for r in ROWS)
            yield tuple(col)
            return
        for values in permutations([a for a in range(3) if a not in [col[d] for d in row]]):
            if any(c in [col[k] for k in ROWS[MATE[d]//3]] for d,c in zip(free,values)):
                continue
            for d,c in zip(free,values):
                col[d]=col[MATE[d]]=c
            yield from visit()
            for d in free:
                col[d]=col[MATE[d]]=-1
    return list(visit())


def faces(rows, mate):
    # Follow the face on the left, always taking the preceding dart.
    prev = {x:r[i-1] for r in rows for i,x in enumerate(r)}
    assert set(mate)==set(prev)
    todo = set(prev)
    while todo:
        start = d = min(todo)
        face = []
        while d in todo:
            todo.remove(d)
            face.append(d)
            d = prev[mate[d]]
        assert d==start
        yield tuple(face)


def splice(mate, pairs):
    # Connect specified ports in the cut disk. A port joined to its
    # existing mate closes a circle. Retain a dart to identify its color.
    circles = []
    for x,y in pairs:
        u,v = mate[x],mate[y]
        del mate[x],mate[y]
        if u==y:
            assert v==x
            circles.append(x)
        else:
            mate[u]=v
            mate[v]=u
    return circles


def smooth(edge):
    u,v = edge
    x = 3*u+G[u].index(v)
    y = MATE[x]
    def ports(z):
        return [3*(z//3)+(z+k)%3 for k in (1,2)]
    a,b = ports(x)
    c,d = ports(y)
    m = MATE.copy()
    del m[x],m[y]
    assert not splice(m,[(a,d),(b,c)])
    rows = tuple(r for i,r in enumerate(ROWS) if i not in (u,v))
    # The zip has the two through sheets and a disk on the marked edge.
    return rows,m,('Z',(a,b,c,d),(x,))


def reductions(rows, mate, ops, circles, strict=False):
    if not rows:
        assert not mate
        yield ops, circles
        return
    if any(mate[x] in r for r in rows for x in r):
        assert not strict
        return
    f = min(faces(rows,mate),key=lambda s:(len(s),s))
    n = len(f)
    if n>4:
        assert not strict
        return
    owning = {x:r for r in rows for x in r}
    assert n>=2 and len({owning[d] for d in f})==n
    ext = tuple(next(t for t in owning[d] if t not in (d,mate[f[i-1]]))
                for i,d in enumerate(f))
    smaller = tuple(r for r in rows if not set(r).intersection(f))
    m = mate.copy()
    for d in f:
        y = m.pop(d)
        del m[y]
    if n==3:
        yield from reductions(smaller+(ext,),m,ops+[('T',ext,f)],circles,strict)
    else:
        for b in range(1 if n==2 else 2):
            a = ext[b:]+ext[:b]
            g = f[b:]+f[:b]
            mm = m.copy()
            cs = splice(mm,list(zip(a[::2],a[1::2])))
            op = ('B' if n==2 else 'S',a,g)
            yield from reductions(smaller,mm,ops+[op],circles+cs,strict)


def half_euler(ops,circles,c):
    # Entry k is the Euler characteristic of the surface omitting color k.
    # Count retained disks minus seam intervals minus incoming arcs.
    chi = [0,0,0]
    for kind,ext,inner in ops:
        x = [c[t] for t in ext]
        y = [c[t] for t in inner]
        if kind=='T':
            if len(set(x))!=3:
                return None
            # Cone on a four-cycle (one disk) minus one incoming arc.
            continue
        if kind=='Z':
            if x[0]!=x[3] or x[1]!=x[2]:
                return None
            lower = x[:2]
            sheets = lower+y
            seams = 1
            assert sorted(sheets)==[0,1,2]
        else:
            if x[::2]!=x[1::2]:
                return None
            lower = x[::2]
            if kind=='B':
                sheets = lower+y
                seams = 1
                assert sorted(sheets)==[0,1,2]
            else:
                assert kind=='S' and y[1]==y[3]
                sheets = lower+[y[0],y[2],y[1]]
                seams = 2
                for j in (0,1):
                    assert sorted([lower[j],y[2*j],y[1]])==[0,1,2]
        for k in range(3):
            chi[k] += sum(i!=k for i in sheets)-seams-sum(i!=k for i in lower)
    for d in circles:
        for k in range(3):
            chi[k] += c[d]!=k
    return tuple(chi)


def generate(edge,degree,cols):
    rows,m,z = smooth(edge)
    for ops,circles in reductions(rows,m,[z],[]):
        # Place dots only on the first rim of bigons or on a circle disk.
        rim = [f[0] for kind,a,f in ops if kind=='B']
        slots = rim+circles
        bounds = [2]*len(rim)+[3]*len(circles)
        bare = 1-len(rim)-2*len(circles)
        evaluations = [(i,half_euler(ops,circles,c)) for i,c in enumerate(cols)]
        for dots in product(*(range(k) for k in bounds)):
            if bare+2*sum(dots)!=degree:
                continue
            result = {}
            for i,chi in evaluations:
                if chi is None:
                    continue
                powers = [0,0,0]
                for slot,count in zip(slots,dots):
                    powers[cols[i][slot]] += count
                assert 2*sum(powers)-sum(chi)==degree
                result[i] = (tuple(powers),chi)
            desc = dict(edge=edge,operations=ops,circles=circles,dots=dots,degree=degree)
            yield desc,result


@lru_cache(None)
def polynomial(powers,exps):
    # Frobenius is unnecessary. Expand one binomial factor at a time,
    # representing binary polynomials by supports of exponent triples.
    vals = {powers}
    for k,h in enumerate(exps):
        assert h>=0
        for _ in range(h):
            new = set()
            for m in vals:
                for j in range(3):
                    if j==k:
                        continue
                    a = list(m)
                    a[j] += 1
                    new.symmetric_difference_update([tuple(a)])
            vals = new
    return frozenset(vals)


def pair(left,right):
    terms = []
    for i in sorted(left.keys() & right.keys()):
        p,c = left[i]
        q,d = right[i]
        m = tuple(a+b for a,b in zip(p,q))
        euler = tuple(a+b for a,b in zip(c,d))
        assert all(x%2==0 for x in euler)
        denom = tuple(x//2 for x in euler)
        assert sum(m)==sum(denom)
        terms.append((m,denom))
    common = tuple(max([0]+[d[k] for p,d in terms]) for k in range(3))
    poly = set()
    for m,d in terms:
        poly.symmetric_difference_update(polynomial(m,tuple(x-y for x,y in zip(common,d))))
    den = polynomial((0,0,0),common)
    assert den and (not poly or poly==den)
    return int(bool(poly)),len(terms),common


def rank(rows):
    vecs = [sum(bit<<i for i,bit in enumerate(row)) for row in rows]
    basis = {}
    for v in vecs:
        while v:
            k = v.bit_length()
            if k not in basis:
                basis[k]=v
                break
            v ^= basis[k]
    return len(basis)


def main():
    assert Counter(map(len,faces(ROWS,MATE)))=={5:12,6:4}
    cols = colorings()
    assert len(cols)==180
    rows,mm,z = smooth(MARK)
    coeff = Counter()
    count = 0
    for ops,circles in reductions(rows,mm,[z],[],strict=True):
        count+=1
        b = sum(kind=='B' for kind,a,r in ops)
        c = len(circles)
        for ds in product(*([range(2)]*b+[range(3)]*c)):
            coeff[2*sum(ds)-b-2*c]+=1
    assert count==7 and sorted(coeff.items())==list(zip(range(-5,6),[2,1,12,3,22,4,22,3,12,1,2]))
    print('K1 reduction leaves',count,'total',sum(coeff.values()),'degrees',sorted(coeff.items()))
    inputs = list(generate(MARK,1,cols))
    print('marked',MARK,'zipped inputs',len(inputs),'support sizes',[len(x) for _,x in inputs])
    assert len(inputs)==4
    tests = []
    matrix = []
    details = []
    for edge in EDGES:
        for desc,data in generate(edge,-1,cols):
            results = [pair(data,x) for _,x in inputs]
            row = [r[0] for r in results]
            if rank(matrix+[row])>len(matrix):
                tests.append(desc)
                matrix.append(row)
                details.append(results)
                print('tester',edge,'row',row,'colorings',[r[1] for r in results])
            if len(matrix)==4:
                break
        if len(matrix)==4:
            break
    assert rank(matrix)==4
    print('rank',rank(matrix))
    out = dict(inputs=[d for d,x in inputs],testers=tests,pairing=matrix,entries=details)
    with open('closed_w4.json','x') as f:
        json.dump(out,f,indent=1)
        f.write('\n')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()
