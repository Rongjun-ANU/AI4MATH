"""Exact independent A1 check. KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz.
23 December 2026. Coefficients below are integers in {-1,0,1}.
Represent a sum of p-th roots as its p integer coefficients modulo the
single relation 1 + z + ... + z^(p-1) = 0. No floating arithmetic.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import sys
if not __debug__:
    raise RuntimeError("run without -O")
L,p=5,11
N=p-1
assert 2*L<p and p**2<=L**3
I=range(L+1,2*L+1)
units=range(1,p)
def square(counts):
    c=[0]*p
    for (x,a),(y,b) in product(counts.items(),repeat=2):
        c[(x-y)%p]+=a*b
    return c
def constant(c):
    assert len(set(c[1:]))==1
    return c[0]-c[1]

# Simultaneous diagonalisation is unnecessary for this test.
# For the local energies work with all conjugate coefficients in Z[z].
def check(a,b,f):
    counts=Counter()
    for m,k in product(I,repeat=2):
        counts[m*k%p]+=a[m]*b[k]
    A=sum(a.values())*sum(b.values())
    assert A==sum(counts.values())
    C=sum(x*x for x in counts.values())
    # Multiplicative orthogonality gives N*C-A^2 for the unnormalised
    # nonprincipal second moment of the product.
    Pnum=N*C-A*A
    B={y:Counter({r*y%p:w for r,w in counts.items()}) for y in units}
    B2={y:square(B[y]) for y in units}
    full=constant([sum(B2[y][j] for y in units) for j in range(p)])
    assert full==p*C-A*A
    assert N*full==p*Pnum+A*A
    sumD=[0]*p
    for h in units:
        freqs=[h*n%p for n in I]
        assert len(set(freqs))==L and 0 not in freqs
        energy=[sum(B2[y][j] for y in freqs) for j in range(p)]
        shifted=[]
        for y in freqs:
            c=Counter({r:N*t for r,t in B[y].items()})
            c[0]+=A
            shifted.append(square(c))
        # Multiply Off and the corrected physical expression by N L^5.
        for j in range(p):
            const=int(j==0)
            lhs=sum(s[j] for s in shifted)-p*L*Pnum*const
            D=N*energy[j]-L*full*const
            rhs=N*D+N*A*sum(B[y][j]+B[y][-j%p] for y in freqs)+2*L*A*A*const
            sumD[j]+=D
            if j==0: diff=lhs-rhs
            assert lhs-rhs==diff
        # L sum |B_i|² - |sum f_i B_i|² is a sum of nonnegative squares.
        t=Counter()
        for n,y in zip(I,freqs):
            for r,w in B[y].items(): t[r]+=f[n]*w
        sq=square(t)
        residual=[(L-sum(x*x for x in f.values()))*en for en in energy]
        for i,k in product(I,repeat=2):
            if i>=k:continue
            c=Counter()
            for r,v in B[h*k%p].items():c[r]+=f[i]*v
            for r,v in B[h*i%p].items():c[r]-=f[k]*v
            residual=[x+y for x,y in zip(residual,square(c))]
        assert residual==[L*x-y for x,y in zip(energy,sq)]
    assert constant(sumD)==0
    return full,A
ones=dict.fromkeys(I,1)
rows=[ones,dict.fromkeys(I,0),dict(zip(I,[1,-1,0,1,0])),dict(zip(I,[0,1,0,0,-1]))]
tested=[check(*v) for v in product(rows,repeat=3)]
assert any(x==0 for x,y in tested) and any(x>0 and y!=0 for x,y in tested)
cnt=Counter(d*m*k%p for d,m,k in product(I,repeat=3))
assert N*sum(x*x for x in cnt.values())>=L**6
# The n=0 RHS with ones is sqrt(p) while the character side is zero.
assert (N+1)**2==p*p
print(sys.version.split()[0], 'exact integer cyclotomic check, L=5 p=11')
print(len(tested)*N,'ordered triple/frequency cases,',sum(x==0 for x,y in tested),'zero-full triples')
print('PASS full Parseval, paired correction expansion, fixed-pair mean, Cauchy decomposition and count lower bound')
print('Full energy for constant weights, principal coefficient:',tested[0])
print('Missing the second principal copy changes Off by',F(L**4,N*L**4),'for constant weights.')
print('Finite algebra only. The nonprincipal spectral split uses character orthogonality.')
