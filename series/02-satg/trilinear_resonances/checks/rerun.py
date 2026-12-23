#!/usr/bin/env python3
"""SATG 02-A1 finite diagnostics adapted from the OpenMath submission.
KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz · 23 December 2026.

Dependencies: Python 3.9+ standard library only.  From the candidate directory run
    python3 checks/rerun.py
The tests use direct sums (no FFT and no optimiser).  Floating comparisons use
absolute tolerance 2e-8 unless printed otherwise; rational arithmetic is exact.
No asymptotic statement, CGL, GRH, or external theorem is tested here.
"""
from fractions import Fraction as F
import cmath
import math

TOL = 2e-8

def require(ok, message):
    if not ok:
        raise AssertionError(message)

def close(a, b, message, tol=TOL):
    require(abs(a-b) <= tol, f"{message}: |{a-b}| > {tol}")

def exp_unit(x):
    return cmath.exp(2j*math.pi*x)

def character_data(p):
    n = p-1
    root = next(g for g in range(2,p) if len({pow(g,j,p) for j in range(n)}) == n)
    powers = [pow(root,j,p) for j in range(n)]
    logs = [0]*p
    for j,x in enumerate(powers):
        logs[x] = j
    def chi(j,x):
        return exp_unit((j*logs[x % p] % n)/n) if x % p else 0j
    return root, powers, logs, chi

def rational_checks():
    # The three exponents in sqrt(A*p*L)/L^3 at p=L^beta.
    for beta in [F(101,100), F(6,5), F(9,7)-F(1,1000)]:
        exponents = [3*beta/4-1, 7*beta/6-F(3,2), beta-F(13,10)]
        require(max(exponents) < 0, "subcritical slack")
        a_exponents = [beta/2-1, 4*beta/3-2, beta-F(8,5)]
        require(max(a_exponents) < 0, "A/L^4 slack")
        require(2*F(1,20)+beta/2-1 < 0, "Gram row-sum slack")
    endpoint = F(9,7)
    require(7*endpoint/6-F(3,2) == 0, "9/7 endpoint must remain excluded")
    require(3*endpoint/4-1 == F(-1,28), "first endpoint exponent")
    require(endpoint-F(13,10) == F(-1,70), "third endpoint exponent")
    # Four terms in the general CGL upper bound at beta=4/3.
    beta = F(4,3)
    got = [F(3,2)-beta/2, F(1,2)+beta/4, 2*beta/3, F(1,5)+beta/2]
    require(got == [F(5,6),F(5,6),F(8,9),F(13,15)], "critical exponents")
    require(beta-F(8,9) == F(4,9), "subgroup s exponent")
    require(F(4,9) > beta-1, "2Ls<p fails at criticality")
    # Local perturbation and cutoff limits.
    require(F(1,18)-3*F(1,20) == F(-17,180), "epsilon=L^-1/20 example")
    require(F(1,54)+F(17,54) == F(1,3), "radius comparison endpoint")
    require(1+F(4,9)-F(4,3) == F(1,9), "critical 2Ls/p exponent")
    require(F(1,4)-F(1,9) == F(5,36), "anchor limiting exponent")
    require(F(1,27)-F(1,12) == F(-5,108), "high-side limiting exponent")
    require(F(1,9)/2 == F(1,18), "energy versus amplitude")
    print("Exact exponent and cutoff arithmetic: PASS")

def inversion_and_lower_bound():
    max_inversion = max_parseval = max_average = 0.0
    min_witness_margin = math.inf
    for L,p in [(5,11),(6,13),(8,19)]:
        I = list(range(L+1,2*L+1)); N = p-1
        _,_,_,chi = character_data(p)
        ep = lambda x: exp_unit((x%p)/p)
        a = [exp_unit(n*n/17)*(n%4)/3 for n in I]
        b = [exp_unit(-n/11)*(n%5)/4 for n in I]
        c = [exp_unit(n/13)*(1 if n%3 else -0.5) for n in I]
        arrays = [a,b,c]
        for v in arrays:
            lhs = sum(abs(sum(vn*chi(j,n) for vn,n in zip(v,I)))**2 for j in range(N))
            rhs = N*sum(abs(vn)**2 for vn in v)
            close(lhs,rhs,"interval Parseval")
            max_parseval = max(max_parseval,abs(lhs-rhs))
        counts = [0]*p
        for d in I:
            for m in I:
                for k in I:
                    counts[d*m*k%p] += 1
        require(N*sum(x*x for x in counts) >= L**6, "energy Cauchy lower bound")
        for h in range(1,p):
            direct = sum(a[i]*b[j]*c[k]*ep(h*d*m*k0)
                         for i,d in enumerate(I) for j,m in enumerate(I) for k,k0 in enumerate(I))
            coeffs = []
            for j in range(N):
                cj = sum(ep(h*r)*chi(j,r).conjugate() for r in range(1,p))/N
                if j == 0:
                    close(cj,-1/N,"principal coefficient")
                else:
                    close(abs(cj),math.sqrt(p)/N,"nonprincipal Gauss modulus")
                ds = [sum(vn*chi(j,n) for vn,n in zip(v,I)) for v in arrays]
                coeffs.append(cj*ds[0]*ds[1]*ds[2])
            close(direct,sum(coeffs),"multiplicative inversion")
            max_inversion = max(max_inversion,abs(direct-sum(coeffs)))
            common = []
            for j in range(N):
                tchi = sum(counts[r]*ep(h*r)*chi(j,r) for r in range(1,p))
                common.append(tchi)
            avg = sum(abs(t)**2 for t in common)/N
            energy = sum(x*x for x in counts)
            close(avg,energy,"common-character mean square")
            max_average = max(max_average,abs(avg-energy))
            min_witness_margin = min(min_witness_margin,N*max(abs(t)**2 for t in common)/L**6-1)
    require(min_witness_margin >= -TOL, "common-character witness")
    print(f"Character inversion, Parseval, and lower-bound finite checks: PASS "
          f"(errors {max_inversion:.2e}, {max_parseval:.2e}, {max_average:.2e})")

def distance_and_cubic_checks():
    max_distance = max_cubic = max_central = 0.0
    for L,p in [(6,13),(7,17)]:
        I = list(range(L+1,2*L+1)); N=p-1
        _,_,_,chi = character_data(p)
        for ell in [1,min(2,N-1)]:
            a = [exp_unit(n/9)*(n%3)/2 for n in I]
            D = sum(an*chi(ell,n) for an,n in zip(a,I)); x=D/L
            z = D/abs(D) if D else 1+0j
            d = (sum(abs(an-z*chi(ell,n).conjugate())**2 for an,n in zip(a,I))/L)
            identity = sum(abs(an)**2 for an in a)/L+1-2*abs(x)
            close(d,identity,"phase-minimised distance")
            # Exercise x=0 explicitly. Every phase gives the same distance here.
            for phase in [1+0j,exp_unit(1/11)]:
                close(sum(abs(phase*chi(ell,n).conjugate())**2 for n in I)/L,1,
                      "phase convention for zero weight")
            max_distance=max(max_distance,abs(d-identity))
            require(d <= 2-2*abs(x)+TOL,"distance upper bound")
            rho = 0.9
            scaled_minimum = rho*rho*sum(abs(an)**2 for an in a)/L+1-2*rho*abs(x)
            require(scaled_minimum >= (1-rho)**2-TOL,"scaled near-maximiser defect floor")
            eps = 0.03
            zs = [1+0j,exp_unit(1/7),exp_unit(-1/5)]
            # Each perturbed multiplier is a convex combination of unit phases.
            bs = [[(exp_unit(n/(11+j))-1)/2 for n in I] for j in range(3)]
            ys = [sum(b)/L for b in bs]
            weights = [[zeta*chi(ell,n).conjugate()*(1+eps*bn) for bn,n in zip(b,I)]
                       for zeta,b in zip(zs,bs)]
            require(all(abs(bn)<=1+TOL for b in bs for bn in b),"bounded perturbation")
            require(all(abs(an)<=1+TOL for a in weights for an in a),"bounded inputs")
            central = math.prod(sum(an*chi(ell,n) for an,n in zip(a,I))/L for a in weights)
            expanded = 1+eps*sum(ys)+eps**2*(ys[0]*ys[1]+ys[0]*ys[2]+ys[1]*ys[2])+eps**3*ys[0]*ys[1]*ys[2]
            close(central,math.prod(zs)*expanded,"cubic expansion of the central product")
            max_cubic=max(max_cubic,abs(central-zs[0]*zs[1]*zs[2]*expanded))
            for zeta,b in zip(zs,bs):
                dist = sum(abs(zeta*chi(ell,n).conjugate()*(1+eps*bn)-zeta*chi(ell,n).conjugate())**2
                           for bn,n in zip(b,I))/L
                require(dist <= eps**2+TOL,"mean-square perturbation distance")
            # The central Gauss phase is a separate factor, not a fourth leg factor.
            g = sum(exp_unit(r/p)*chi(ell,r).conjugate() for r in range(1,p))/math.sqrt(p)
            for h in range(1,p):
                ch = sum(exp_unit((h*r % p)/p)*chi(ell,r).conjugate() for r in range(1,p))/N
                direct_phase = ch*N/math.sqrt(p)
                predicted_phase = g*chi(ell,h)
                close(direct_phase,predicted_phase,"twisted Gauss phase")
                observed = ch*math.sqrt(N)*central
                predicted = math.sqrt(p/N)*predicted_phase*math.prod(zs)*expanded
                close(observed,predicted,"single central phase in normalised sum")
                max_central = max(max_central,abs(observed-predicted))
    print(f"Phase/distance and exact cubic bookkeeping: PASS "
          f"(errors {max_distance:.2e}, {max_cubic:.2e}, {max_central:.2e})")

def centred_energy_checks():
    max_off = max_second_dual = max_mean = max_pair = 0.0
    cases = 0
    zero_cases = physical_count = other_count = 0
    for L,p in [(8,17),(12,29),(16,43),(24,71)]:
        I=list(range(L+1,2*L+1)); N=p-1
        _,_,_,chi=character_data(p)
        ep=lambda x: exp_unit((x%p)/p)
        # Outside the domain of (4.1), a=b=1 gives left side zero and
        # would give right side sqrt(p) with the usual extension at zero.
        require(all(chi(j,0)==0 for j in range(1,N)), "character extension at zero")
        close((N*L**2+L**2)/(math.sqrt(p)*L**2), math.sqrt(p), "n=0 obstruction")
        outside=sorted(set(range(1,p))-set(I))
        common=[chi(1,n).conjugate() for n in I]
        asym=[exp_unit(n*n/13)*(n%4)/3 for n in I]
        other=[exp_unit(-n/7)*(n%5)/4 for n in I]
        mixed=[exp_unit(n/11) for n in I]
        for a,b,f in [(common,common,common),(asym,other,mixed),([0j]*L,common,mixed)]:
            x=lambda v,j: sum(vn*chi(j,n) for vn,n in zip(v,I))/L
            gauss={j:sum(ep(y)*chi(j,y).conjugate() for y in range(1,p))/math.sqrt(p)
                   for j in range(1,N)}
            Z={j:gauss[j]*x(a,j)*x(b,j) for j in range(1,N)}
            P=sum(abs(x(a,j)*x(b,j))**2 for j in range(1,N))
            A0=sum(a)*sum(b)
            B={y:sum(an*bn*ep(m*k*y) for m,an in zip(I,a) for k,bn in zip(I,b))
               for y in range(1,p)}
            Efull=sum(abs(v)**2 for v in B.values())
            close(Efull,p/N*L**4*P+abs(A0)**2/N,"second dual identity")
            max_second_dual=max(max_second_dual,abs(Efull-(p/N*L**4*P+abs(A0)**2/N)))
            if Efull == 0:
                zero_cases += 1
            dsum=0j
            for h in range(1,p):
                BH=[B[h*n%p] for n in I]
                Eh=sum(abs(v)**2 for v in BH)
                t=sum(fn*bn for fn,bn in zip(f,BH))
                uncentred=N*Eh/L**5
                pair_rhs=abs(t)**2/(L**6/N)
                require(uncentred+TOL >= pair_rhs,"pair Cauchy")
                max_pair=max(max_pair,pair_rhs-uncentred)
                D=uncentred-Efull/L**4
                dsum += D
                ZH={j:z*chi(j,h) for j,z in Z.items()}
                BA=[sum(z*chi(j,n) for j,z in ZH.items()) for n in I]
                off=p/(N*L)*sum(abs(v)**2 for v in BA)-p/N*P
                physical=[(N*bh+A0)/(math.sqrt(p)*L**2) for bh in BH]
                for idx,n in enumerate(I):
                    close(BA[idx],physical[idx],f"completed dual at n={n}")
                    physical_count += 1
                for n in outside:
                    actual=sum(z*chi(j,n) for j,z in ZH.items())
                    predicted=(N*B[h*n%p]+A0)/(math.sqrt(p)*L**2)
                    close(actual,predicted,f"nonzero outside I at n={n}")
                    other_count += 1
                correction=(2*(A0*sum(BH).conjugate()).real/L**5
                            +2*abs(A0)**2/(N*L**4))
                max_off=max(max_off,abs(off-D-correction))
                close(off,D+correction,"centred off-diagonal identity")
                cases += 1
            close(dsum/N,0,"fixed-pair centred mean")
            max_mean=max(max_mean,abs(dsum/N))
    require(other_count+physical_count==23112,"full nonzero domain coverage")
    print(f"Completed dual: PASS ({physical_count} on I, {other_count} elsewhere, n=0 excluded)")
    require(zero_cases == 4,"E_full=0 coverage")
    require(cases==468 and physical_count==8448,"coverage of pair-frequency checks")
    print(f"Centred defect, principal corrections, pair Cauchy, and E_full=0: PASS "
          f"({cases} cases; errors {max_off:.2e}, {max_second_dual:.2e}, {max_mean:.2e})")

def project(a,H,p):
    # The projection averages on all nonzero residues, including those outside I.
    return [0j]+[sum(a[h*n%p] for h in H)/len(H) for n in range(1,p)]

def subgroup_and_lattice_checks():
    cases=0; max_projection=0.0; max_identity=0
    for p in [13,17,19,23,29,31]:
        N=p-1; _,powers,_,_=character_data(p)
        for L in range(2,(p-1)//2+1):
            if 2*L>=p: continue
            I=list(range(L+1,2*L+1)); Iset=set(I)
            for s in range(2,N+1):
                if N%s or 2*L*s>=p: continue
                H=powers[::N//s]
                require(len(set(H))==s,"subgroup size")
                unseen=set(range(1,p)); cosets=[]
                while unseen:
                    x=min(unseen); C=sorted({x*h%p for h in H})
                    require(not set(C)<=Iset,"contained coset under 2Ls<p")
                    require(sum(C)%p==0,"zero coset sum")
                    cosets.append(C); unseen.difference_update(C)
                a=[exp_unit(n/7)*(n%4)/3 if n in Iset else 0j for n in range(p)]
                require(all(a[n]==0 for n in range(p) if n not in Iset),"interval support")
                pa=project(a,H,p)
                ppa=project(pa,H,p)
                for n in range(1,p):
                    close(ppa[n],pa[n],"projection idempotence")
                for C in cosets:
                    expected=sum(a[n] for n in C if n in Iset)/s
                    for n in C:
                        close(pa[n],expected,"coset projection on full group")
                residual=sum(abs(a[n]-pa[n])**2 for n in range(1,p))
                energy=sum(abs(a[n])**2 for n in I)
                close(energy,residual+sum(abs(x)**2 for x in pa),"orthogonal splitting")
                require(residual+TOL>=energy/s,"projection floor")
                max_projection=max(max_projection,energy/s-residual)
                rC=[sum(x in Iset for x in C) for C in cosets]
                rh=[sum(h*x%p in Iset for x in I) for h in H]
                max_identity=max(max_identity,abs(sum(rh)-sum(r*r for r in rC)))
                require(sum(rh)==sum(r*r for r in rC),"lattice/coset count")
                cases+=1
    require(cases==38,"subgroup case coverage")
    L,p,H=6,13,[1,3,9]
    C={7*h%p for h in H}
    require(C=={7,8,11} and C<=set(range(L+1,2*L+1)),"contained coset witness")
    require(2*L*len(H)>=p,"outside the projection bound's hypothesis")
    a=[complex(n in C) for n in range(p)]
    residual=sum(abs(x-y)**2 for x,y in zip(a,project(a,H,p)))
    close(residual,0,"contained coset residual")
    require(residual < len(C)/len(H)-TOL,"positive floor fails outside its range")
    print("Contained coset at L=6, p=13 outside 2Ls<p: PASS (zero residual)")
    print(f"Small-subgroup projection and lattice/coset identities: PASS "
          f"({cases} cases; errors {max_projection:.2e}, {max_identity})")

def quadruple_checks():
    for K in range(1,31):
        count=0
        # 2K<N, so no modular wraparound in the R6.9 index calculation.
        for j1 in range(1,K+1):
            for j2 in range(1,K+1):
                for j3 in range(1,K+1):
                    for j4 in range(1,K+1):
                        count += j1+j2 == j3+j4
        require(count==(2*K**3+K)//3,"R6.9 ordered quadruple count")
    print("R6.9 exact ordered-quadruple formula (K=1,...,30): PASS")

def main():
    rational_checks()
    inversion_and_lower_bound()
    distance_and_cubic_checks()
    centred_energy_checks()
    subgroup_and_lattice_checks()
    quadruple_checks()
    print("ALL REVISED FINITE AND EXACT-RATIONAL CHECKS PASSED")
    print("Scope: implementation and algebra only; CGL, GRH and asymptotic arguments require written proofs.")

if __name__ == "__main__":
    main()
