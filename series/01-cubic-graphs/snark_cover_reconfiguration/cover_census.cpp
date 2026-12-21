// Gemini 4 Neon, GPT 6.3 Astra and Igniz
// C++17. Complete sorted search. No catalogues, sampling or search cap.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Mask = uint64_t;
using Edge = pair<int,int>;
using State = array<uint8_t,6>;
using Edges = vector<Edge>;
void check(bool ok) { if (!ok) throw logic_error("census invariant"); }
Mask bit(int i) { return Mask(1)<<i; }
int first(Mask v) { return __builtin_ctzll(v); }

struct Forest {
    vector<int> p;
    explicit Forest(int n): p(n,-1) {}
    int root(int i) { return p[i]<0 ? i : p[i]=root(p[i]); }
    void join(int a,int b) {
        a=root(a); b=root(b);
        if(a==b) return;
        if(p[a]>p[b]) swap(a,b);
        p[a]+=p[b]; p[b]=a;
    }
    string hist() const {
        map<int,int> h;
        for(int x:p) if(x<0) ++h[-x];
        string r;
        for(auto [s,c]:h) r+=(r.empty()?"":",")+to_string(s)+"x"+to_string(c);
        return r.empty()?"-":r;
    }
};

struct Census {
    Edges edges;
    int n,m,q,k;
    Mask full;
    vector<Mask> inc,pm;
    vector<vector<pair<int,int>>> swaps;
    vector<vector<int>> near;
    vector<State> states;
    State path{};
    void match(Mask left, Mask chosen) {
        if(!left) { pm.push_back(chosen); return; }
        int v=first(left);
        for(Mask a=inc[v]; a; a&=a-1) {
            auto [u,w]=edges[first(a)];
            Mask endpoints=bit(u)|bit(w);
            if((left&endpoints)==endpoints) match(left^endpoints,chosen|bit(first(a)));
        }
    }
    int lookup(Mask x) const {
        auto it=lower_bound(pm.begin(),pm.end(),x);
        check(it!=pm.end() && *it==x);
        return int(it-pm.begin());
    }
    explicit Census(Edges e):edges(std::move(e)),n(int(edges.size())*2/3),
            m(int(edges.size())),full(0),inc(n) {
        check(m<63 && 3*n==2*m);
        full=bit(m)-1;
        for(int i=0;i<m;++i) {
            auto [a,b]=edges[i];
            check(0<=a && a<n && 0<=b && b<n && a!=b && !(inc[a]&inc[b]));
            inc[a]|=bit(i); inc[b]|=bit(i);
        }
        for(auto d:inc) check(__builtin_popcountll(d)==3);
        match(bit(n)-1,0);
        sort(pm.begin(),pm.end()); q=int(pm.size()); check(q<=256);
        near.resize(q); swaps.resize(q*q);
        for(int a=0;a<q;a++) for(int b=0;b<a;b++) {
            Mask rest=pm[a]^pm[b];
            vector<Mask> loops;
            while(rest) {
                int start=edges[first(rest)].first, v=start;
                Mask ring=0;
                do {
                    check((rest&inc[v])!=0);
                    int f=first(rest&inc[v]);
                    rest^=bit(f); ring|=bit(f);
                    v^=edges[f].first^edges[f].second;
                } while(v!=start);
                check(__builtin_popcountll(ring)%2==0);
                loops.push_back(ring);
            }
            if(loops.size()==1) {
                near[a].push_back(b); near[b].push_back(a);
            } else for(auto l:loops)
                swaps[b*q+a].emplace_back(lookup(pm[b]^l),lookup(pm[a]^l));
        }
    }
    // Track edge sets covered at least once and at least twice.
    void enumerate(int pos,int lo,Mask one,Mask two) {
        bool bf=k==6;
        if(__builtin_popcountll(full^one)>(k-pos)*n/2) return;
        if(pos==k-1 && bf) {
            if(one!=full) return;
            auto it=lower_bound(pm.begin()+lo,pm.end(),full^two);
            if(it!=pm.end() && *it==(full^two)) {
                path[pos]=uint8_t(it-pm.begin()); states.push_back(path);
            }
            return;
        }
        for(int a=lo;a<q;a++) {
            Mask x=pm[a];
            if(bf && (x&two)) continue;
            path[pos]=uint8_t(a);
            if(pos+1==k) {
                if((one|x)==full) states.push_back(path);
            } else enumerate(pos+1,a,one|x,two|(one&x));
        }
    }
    int id(State s) const {
        sort(s.begin(),s.begin()+k);
        auto it=lower_bound(states.begin(),states.end(),s);
        check(it!=states.end() && *it==s);
        return int(it-states.begin());
    }
    // The second edge of each spoke/link pair is the outgoing link.
    // Return packed sign bits, with the first claw in the low bit.
    int turns(Mask x) const {
        int h=n/4, out[7]={};
        check(h==5 || h==7);
        for(int i=0;i<h;++i) {
            int count=0;
            for(int a=0;a<3;++a) if(x & bit(6*i+2*a+1)) { out[i]=a; ++count; }
            check(count==1);
        }
        int code=0;
        for(int i=0;i<h;++i) {
            int in=i ? out[i-1] : (3-out[h-1])%3;
            check(out[i]!=in);
            if(out[i]==(in+1)%3) code|=1<<i;
        }
        return code;
    }
    // An independent ordered-pair test using four distinct labels.
    bool closes(int d, int s) const {
        unsigned reachable=1u<<1;  // (0,1)
        for(int i=0;i<n/4;++i) if((d^s)&(1<<i)) {
            unsigned next=0;
            for(int u=0;u<16;++u) if(reachable & (1u<<u)) {
                int plus=u/4, minus=u%4;
                for(int z=0;z<4;++z) if(z!=plus && z!=minus)
                    next|=1u<<((d&(1<<i)) ? 4*z+plus : 4*minus+z);
            }
            reachable=next;
        }
        return reachable & (1u<<4);  // (1,0)
    }
    void check_words(const Forest &p, const Forest &u) const {
        int h=n/4, words=1;
        for(int i=0;i<h;++i) words*=3;
        vector<int> signs, count(words), pLabel(states.size(),-1), uLabel(states.size(),-1);
        vector<bool> seen(q), attained(q*q);
        for(Mask x:pm) {
            int d=turns(x); check(!seen[d]); seen[d]=true; signs.push_back(d);
        }
        auto label=[](const Forest &forest, vector<int> &labels, int i, int value) {
            while(forest.p[i]>=0) i=forest.p[i];
            if(labels[i]<0) labels[i]=value;
            check(labels[i]==value);
            return -forest.p[i];
        };
        for(int i=0;i<int(states.size());++i) {
            int code=0, mixed=0, d=0;
            const auto &row=states[i];
            if(k==4) {
                Mask x=0,y=0;
                for(int j=0;j<4;++j) { y|=pm[row[j]]&x; x|=pm[row[j]]; }
                d=signs[lookup(y)];
            }
            for(int t=0;t<h;++t) {
                int pos=0;
                for(int j=0;j<k;++j) pos+=(signs[row[j]]>>t)&1;
                if(k==4) {
                    pos-=(d>>t)&1;
                    check(pos==0 || pos==3);
                    code|=(pos/3)<<t;
                } else {
                    check(pos%3==0);
                    code=3*code+pos/3;
                    mixed+=(pos==3);
                }
            }
            if(k==4) {
                attained[d*q+code]=true;
                label(p,pLabel,i,d*q+code);
                label(u,uLabel,i,code);
            } else {
                ++count[code];
                int size=label(p,pLabel,i,code);
                check(mixed>=3 && (mixed!=3 || size==1));
            }
        }
        if(k==4) {
            for(int d=0;d<q;++d) {
                int outgoing=0,incoming=0;
                for(int s=0;s<q;++s) {
                    check(attained[d*q+s]==closes(d,s));
                    outgoing+=attained[d*q+s]; incoming+=attained[s*q+d];
                }
                check(min(outgoing,incoming)>=5*(1<<(h-5)));
            }
        } else for(int i=0;i<words;++i) {
            int x=i,r=0;
            for(int t=0;t<h;++t) { r+=x%3==1; x/=3; }
            auto power=[&](int base) { int y=1; for(int j=0;j<r;++j) y*=base; return y; };
            check(720*count[i]==power(8)-5*power(-4)-5*power(2)+9*power(-2));
        }
    }
    void run(const string &name,int layers) {
        k=layers; path.fill(0); states.clear();
        enumerate(0,0,0,0);
        check(is_sorted(states.begin(),states.end()));
        check(adjacent_find(states.begin(),states.end())==states.end());
        int sz=int(states.size());
        if(name=="J5" || name=="J7") {
            auto power=[&](int a) { int64_t x=1; for(int i=0;i<n/4;i++) x*=a; return x; };
            check(q==power(2));
            if(k==4) check(24LL*sz==power(6)-3*power(4)+3*power(2));
            if(k==6) check(720LL*sz==power(10)-5*power(-2)-5*power(4));
        }
        Forest p(sz),f(sz),u(sz);
        using Profile=pair<Mask,Mask>;
        vector<pair<Profile,int>> profiles;
        profiles.reserve(sz);
        for(int a=0;a<sz;++a) {
            State s=states[a]; Mask one=0,two=0,three=0;
            for(int i=0;i<k;++i) {
                Mask x=pm[s[i]];
                check(!(x&three));
                three|=two&x; two|=one&x; one|=x;
                for(int j=i+1;j<k;++j)
                    for(auto [c,d]:swaps[s[i]*q+s[j]]) {
                        State t=s; t[i]=uint8_t(c); t[j]=uint8_t(d);
                        int b=id(t); p.join(a,b); u.join(a,b);
                    }
            }
            check(one==full && (k!=6 || (two==full && !three)));
            profiles.push_back({{two,three},a});
            if(k<6) for(int i=0;i<k;++i) {
                Mask must=pm[s[i]]&~two;
                for(int c:near[s[i]]) if(c<s[i] && (pm[c]&must)==must) {
                    State t=s; t[i]=uint8_t(c);
                    int b=id(t); f.join(a,b); u.join(a,b);
                }
            }
        }
        if((name=="J5" || name=="J7") && (k==4 || k==6)) check_words(p,u);
        sort(profiles.begin(),profiles.end());
        int groups=0,split=0;
        for(int i=0,j;i<sz;i=j) {
            j=i+1; bool different=false;
            while(j<sz && profiles[j].first==profiles[i].first) {
                if(p.root(profiles[i].second)!=p.root(profiles[j].second)) different=true;
                ++j;
            }
            ++groups; split+=different;
        }
        cout<<name<<" "<<q<<" "<<k<<" "<<sz<<" "<<groups<<" "<<split
            <<" "<<p.hist()<<" "<<(k==6?"-":f.hist())<<" "<<u.hist()<<endl;
    }
};

Edges petersen() {
    return {{0,5},{1,6},{2,7},{3,8},{4,9},{0,1},{1,2},{2,3},{3,4},{4,0},
            {5,7},{7,9},{9,6},{6,8},{8,5}};
}
Edges blanusa(bool second) {
    Edges e; Edge r=second?Edge{2,3}:Edge{3,8};
    for(auto x:petersen()) {
        if(x!=Edge{0,1} && x!=r) e.push_back(x);
        if(min(x.first,x.second)>1) e.emplace_back(x.first+8,x.second+8);
    }
    e.insert(e.end(),{{12,0},{13,1},{10,r.first},{14,r.second}});
    return e;
}
Edges loupekine(bool twist) {
    Edges e;
    for(int i=0;i<3;i++) {
        int a=7*i,b=(a+7)%21;
        for(auto [x,y]:petersen()) if(min(x,y)>2) e.emplace_back(a+x-3,a+y-3);
        int t=twist && i==0;
        e.insert(e.end(),{{a+3,21},{a,b+1+t},{a+4,b+2-t}});
    }
    return e;
}
Edges flower(int k) {
    Edges e;
    for(int j=0;j<4*k;j+=4) {
        int h=(j+4)%(4*k);
        for(int a=1;a<=3;a++) {
            e.emplace_back(j,j+a);
            e.emplace_back(j+a,h+(h==0 && a!=1?5-a:a));
        }
    }
    return e;
}
int main(int argc,char** argv) {
    const bool five=argc==2 && string(argv[1])=="--five";
    if(argc!=1 && !five) return 2;
    for(auto [name,e]:vector<pair<string,Edges>>{
        {"P",petersen()},{"B1",blanusa(false)},{"B2",blanusa(true)},
        {"L1",loupekine(false)},{"L2",loupekine(true)},{"J5",flower(5)},{"J7",flower(7)}}) {
        Census c(e); c.run(name,4);
        if(five) c.run(name,5);
        c.run(name,6);
    }
}
