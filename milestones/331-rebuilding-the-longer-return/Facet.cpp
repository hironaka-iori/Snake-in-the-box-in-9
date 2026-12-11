// Complete the two native returns for a prescribed opposite-facet occupation.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>
#include <intrin.h>

using Bits = std::uint64_t;
using std::array;
using std::vector;
int index_of(Bits bit) { unsigned long i; _BitScanForward64(&i,bit); return int(i); }

struct Choice { int edges=-1; Bits sites=0; };
struct Region {
    vector<int> sites;
    array<Bits,64> adjacent{};
    std::map<std::tuple<Bits,int,int>,Choice> cache;
    void prepare() {
        for (int i=0; i<int(sites.size()); ++i) for (int j=0; j<int(sites.size()); ++j) {
            int x=sites[i]^sites[j];
            if (x && !(x&(x-1))) adjacent[i]|=Bits(1)<<j;
        }
    }
    void search(int tip,int goal,Bits free,Bits path,int edges,Choice &best) {
        if (adjacent[tip]&(Bits(1)<<goal)) {
            if (edges+1>best.edges) best={edges+1,path|(Bits(1)<<goal)};
            return;
        }
        Bits choices=adjacent[tip]&free, rest=free&~adjacent[tip];
        while (choices) {
            Bits bit=choices&-choices; choices^=bit;
            search(index_of(bit),goal,rest,path|bit,edges+1,best);
        }
    }
    Choice optimum(Bits blocked,int a,int b) {
        if (a>b) std::swap(a,b);
        auto key=std::make_tuple(blocked,a,b);
        auto found=cache.find(key);
        if (found!=cache.end()) return found->second;
        Choice best;
        Bits all=(Bits(1)<<sites.size())-1;
        search(a,b,all&~blocked,Bits(1)<<a,0,best);
        if (cache.size()>=100000) cache.clear();
        cache[key]=best;
        return best;
    }
};

struct Forest {
    array<Region,2> region;
    array<vector<int>,2> fixed;
    array<bool,256> interior{}, far{};
    array<int,256> degree{},component{};
    int best=-1, min_report, allowed_components;
    std::uint64_t evaluated=0, admissible=0, matched=0;
    std::set<int> old;
    vector<int> optional,removed,added;

    void change(int v,int delta) {
        far[v]=delta>0;
        for (int d=0;d<8;++d) degree[v^(1<<d)]+=delta;
    }
    bool may_add(int v) const {
        if (far[v] || interior[v] || degree[v]>2) return false;
        for (int d=0;d<8;++d) {
            int w=v^(1<<d);
            if (far[w] && degree[w]>=2) return false;
        }
        return true;
    }
    void record(const array<Choice,2> &selected,int edges) {
        array<bool,512> used{};
        for (auto &p:fixed) for (int v:p) used[v]=true;
        for (int v=0;v<256;++v) used[v+256]=far[v];
        for (int t=0;t<2;++t) for (int j=0;j<int(region[t].sites.size());++j)
            if (selected[t].sites&(Bits(1)<<j)) used[region[t].sites[j]]=true;
        int first=-1,ends=0,count=0;
        for (int v=0;v<512;++v) if (used[v]) {
            ++count;
            int deg=0; for (int d=0;d<9;++d) deg+=used[v^(1<<d)];
            if (deg==1) { ++ends; first=v; }
            if (deg<1 || deg>2) throw std::runtime_error("degree");
        }
        if (ends!=2 || count!=edges+1) throw std::runtime_error("endpoints");
        int prev=-1,v=first;
        vector<int> path;
        while (v!=-1) {
            path.push_back(v);
            int next=-1;
            for (int d=0;d<9;++d) {int w=v^(1<<d); if (used[w] && w!=prev) next=w;}
            prev=v; v=next;
        }
        if (path.size()!=count) throw std::runtime_error("disconnected");
        std::cout<<"p "<<edges;
        for (int w:path) std::cout<<' '<<w;
        std::cout<<'\n';
    }
    struct Pair { int a,b,ca,cb; };
    void evaluate() {
        ++evaluated;
        vector<std::pair<int,int>> crossings;
        for (int t=0;t<2;++t) {
            int x=fixed[t].front(), y=fixed[t].back();
            if (!far[x] && !far[y]) return;
            for (int v:{x,y}) if (far[v]) {
                if (degree[v]>1) return;
                crossings.emplace_back(t,v);
            }
        }
        component.fill(-1);
        int nc=0, nfar=0;
        for (int v=0;v<256;++v) if (far[v]) {
            ++nfar;
            if (interior[v] || degree[v]>2) return;
            if (component[v]>=0) continue;
            if (++nc>int(crossings.size())+1) return;
            vector<int> queue{v};
            component[v]=nc-1;
            bool boundary=false;
            for (size_t j=0;j<queue.size();++j) {
                int u=queue[j]; boundary|=degree[u]<2;
                for (int d=0;d<8;++d) {
                    int w=u^(1<<d);
                    if (far[w] && component[w]<0) {component[w]=nc-1;queue.push_back(w);}
                }
            }
            if (!boundary) return;
        }
        if (nc!=int(crossings.size())+1) return;
        ++admissible;
        array<vector<Pair>,2> options;
        array<Bits,2> blocked{};
        for (int t=0;t<2;++t) {
            vector<int> ports;
            for (int j=0;j<int(region[t].sites.size());++j) {
                int v=region[t].sites[j];
                if (far[v]) {
                    blocked[t]|=Bits(1)<<j;
                    if (degree[v]<2) ports.push_back(j);
                }
            }
            for (int a:ports) for (int b:ports) if (a<b) {
                int ca=component[region[t].sites[a]], cb=component[region[t].sites[b]];
                if (ca!=cb) options[t].push_back({a,b,ca,cb});
            }
            if (options[t].empty()) return;
        }
        for (Pair u:options[0]) for (Pair v:options[1]) {
            array<int,9> parent={0,1,2,3,4,5,6,7,8};
            auto root=[&](int x){while (parent[x]!=x) x=parent[x];return x;};
            auto link=[&](int i,int j){int a=root(i),b=root(4+j);parent[a]=b;return a!=b;};
            bool tree=true;
            for (auto [i,w]:crossings) tree &= link(i,component[w]);
            tree &= link(2,u.ca); tree &= link(2,u.cb);
            tree &= link(3,v.ca); tree &= link(3,v.cb);
            if (!tree) continue;
            ++matched;
            Choice c=region[0].optimum(blocked[0],u.a,u.b);
            if (c.edges<0) continue;
            Choice e=region[1].optimum(blocked[1],v.a,v.b);
            if (e.edges<0) continue;
            int edges=nfar+int(fixed[0].size()+fixed[1].size())+c.edges+e.edges+1;
            if (edges>best) {
                best=edges;
                if (edges>=min_report) record({c,e},edges);
            }
        }
    }
    void add(int left,int start) {
        evaluate();
        if (!left) return;
        for (int j=start;j<256;++j) if (!old.count(j) && may_add(j)) {
            change(j,1); add(left-1,j+1); change(j,-1);
        }
    }
    void omit(int left,int start,int grow) {
        add(grow,0);
        if (!left) return;
        for (int j=start;j<int(optional.size());++j) {
            int v=optional[j]; change(v,-1);omit(left-1,j+1,grow);change(v,1);
        }
    }
    void run(int drops,int fresh) {
        for (auto &r:region) r.prepare();
        for (auto &p:fixed) for (int j=1;j+1<int(p.size());++j) interior[p[j]]=true;
        optional.assign(old.begin(),old.end());
        for (int v:optional) change(v,1);
        omit(drops,0,fresh);
        std::cout<<"s "<<best<<' '<<evaluated<<' '<<admissible<<' '<<matched<<'\n';
    }
};

int main() {
    int losses,adds,report;
    while (std::cin>>losses>>adds>>report) {
        Forest s;
        s.min_report=report;
        for (int j=0;j<5;++j) {
            int n; std::cin>>n;
            vector<int> p(n);for (int &v:p) std::cin>>v;
            if (j<2) s.fixed[j]=p;
            else if (j<4) s.region[j-2].sites=p;
            else s.old.insert(p.begin(),p.end());
        }
        s.run(losses,adds);
    }
}
