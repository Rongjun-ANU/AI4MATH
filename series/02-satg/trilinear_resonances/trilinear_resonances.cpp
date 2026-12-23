// SATG 02-A1 · KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz
// 23 December 2026 · C++17 finite checks and data for the interactive guides.
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>

using Real = long double;
using Complex = std::complex<Real>;
constexpr int L=5, p=11, N=p-1;
constexpr Real L2=L*L, L4=L2*L2, L5=L4*L, L6=L5*L, tolerance=1e-9L;
constexpr std::array<int,L> I{6,7,8,9,10};
using Row = std::array<Complex,p>;
using Modes = std::array<Complex,N>;
const Real tau = 2*std::acos(-1.L);
Complex e(int r) { return std::polar(1.L,tau*(r%p)/p); }
std::array<Row,N> chi{};
Real largest=0;
void require(bool pass, const char* msg) {
    if (!pass) throw std::runtime_error(msg);
}
void equal(Complex a, Complex b, const char* msg) {
    Real err=std::abs(a-b);
    require(err<=tolerance,msg);
    largest=std::max(largest,err);
}
Modes transform(const Row& a) {
    Modes d{};
    Real lhs=0, rhs=0;
    for (int n : I) rhs+=N*std::norm(a[n]);
    for (int j=0;j<N;++j) {
        for (int n : I) d[j]+=a[n]*chi[j][n];
        lhs+=std::norm(d[j]);
    }
    equal(lhs,rhs,"interval Parseval");
    return d;
}
int main(int argc, char** argv) try {
    const bool table=argc==2 && std::string(argv[1])=="--table";
    require(argc==1 || table,"usage: trilinear_resonances [--table]");
    if (table) std::cout<<"j\th\tE_h\tE_full\tD_ab\tOff_ab\tabs_T\n"<<std::setprecision(15);
    int r=1;
    std::array<bool,p> seen{};
    for (int t=0;t<N;++t) {
        require(!seen[r],"character table");
        seen[r]=true;
        for (int j=0;j<N;++j) chi[j][r]=std::polar(1.L,tau*(j*t%N)/N);
        r=2*r%p;
    }
    Modes gauss{};
    for (int j=0;j<N;++j) {
        for (int y=1;y<p;++y) gauss[j]+=e(y)*std::conj(chi[j][y]);
        if (j) equal(std::abs(gauss[j]),std::sqrt(Real(p)),"Gauss modulus");
        else equal(gauss[j],-1.L,"principal coefficient");
    }
    // Character witnesses for Proposition 1.3.
    for (int h=1;h<p;++h) {
        Real mean=0,best=0;
        for (int j=0;j<N;++j) {
            Complex witness{};
            for (int d : I) for (int m : I) for (int k : I)
                witness+=chi[j][d]*chi[j][m]*chi[j][k]*e(h*d*m*k);
            mean+=std::norm(witness)/N;
            best=std::max(best,std::norm(witness));
        }
        require(best+tolerance>=mean && mean+tolerance>=L6/N,"character lower bound");
    }
    int cases=0;
    for (int mode : {0,1,3,-1,-2}) {
        Row a{},b{},f{},B{};
        for (int n : I) {
            if (mode>=0) a[n]=b[n]=f[n]=std::conj(chi[mode][n]);
            else {
                a[n]=mode==-1 ? Complex{} : e(n*n)*(Real(n%4)/3);
                b[n]=std::conj(chi[1][n]);
                f[n]=e(2*n)*(Real(n%5)/4);
            }
        }
        const Modes da=transform(a),db=transform(b),df=transform(f);
        Complex A0=da[0]*db[0];
        Real full=0,P=0,sumD=0;
        for (int y=1;y<p;++y) {
            for (int m : I) for (int k : I) B[y]+=a[m]*b[k]*e(y*m*k);
            full+=std::norm(B[y]);
        }
        for (int j=1;j<N;++j) P+=std::norm(da[j]*db[j]/L2);
        equal(full,p*L4*P/N+std::norm(A0)/N,"full energy (4.2)");
        if (mode==-1) equal(full,0.L,"zero full energy");
        if (mode==0) {equal(full,222.L,"constant total"); equal(A0,25.L,"constant principal term");}
        if (mode==1) equal(full,831.L,"character total");
        for (int h=1;h<p;++h) {
            Complex direct{},spectral{},sumB{};
            Real local=0,dual=0;
            for (int n : I) {
                Complex completed{};
                for (int j=1;j<N;++j)
                    completed+=gauss[j]*chi[j][h]*chi[j][n]*da[j]*db[j]/(std::sqrt(Real(p))*L2);
                const Complex v=B[h*n%p];
                equal(completed,(Real(N)*v+A0)/(std::sqrt(Real(p))*L2),"dual completion (4.1)");
                direct+=f[n]*v;
                sumB+=v;
                local+=std::norm(v);
                dual+=std::norm(completed);
            }
            for (int j=0;j<N;++j)
                spectral+=chi[j][h]*gauss[j]*da[j]*db[j]*df[j]/Real(N);
            equal(direct,spectral,"character inversion");
            const Real D=N*local/L5-full/L4;
            const Real off=(Real(p)/N)*(dual/L-P);
            const Real copy=std::norm(A0)/(N*L4);
            equal(off,D+2*std::real(A0*std::conj(sumB))/L5+2*copy,"centred identity (4.3)");
            require(std::norm(direct)<=L*local+tolerance,"pair Cauchy (4.5)");
            if (mode==0) {equal(local,111.L,"constant window"); equal(copy,0.1L,"principal copy");}
            if (table && (mode==0 || mode==1))
                std::cout<<mode<<'\t'<<h<<'\t'<<local<<'\t'<<full<<'\t'<<D<<'\t'<<off<<'\t'<<std::abs(direct)<<'\n';
            sumD+=D;
            ++cases;
        }
        equal(sumD,0.L,"centred mean (4.4)");
    }
    if (!table)
        std::cout<<"PASS 10 character lower bounds and "<<cases<<" finite cases at L=5, p=11\n"
                 <<"Maximum absolute equality residual "<<largest<<" (limit "<<tolerance<<")\n";
    return 0;
} catch (const std::exception& err) {
    std::cerr<<"FAIL "<<err.what()<<'\n';
    return 1;
}
