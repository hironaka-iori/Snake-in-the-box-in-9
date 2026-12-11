#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using std::vector;
using std::array;

struct Search {
    array<bool,512> used{},fixed{},old{};
    array<int,512> degree{},blocked{};
    int size=0, over=0, target, allowance;
    vector<int> optional, fresh, answer;
    std::uint64_t retained=0, expanded=0, forced_branches=0;

    Search(int t,int k):target(t),allowance(k){}

    void block(int v,int delta){
        for(int i=0;i<9;++i) blocked[v^(1<<i)]+=delta;
    }

    void alter(int v,int delta){
        if(degree[v]>=2) block(v,delta);
        if(degree[v]>=3) over+=delta;
        used[v]=delta>0;
        size+=delta;
        for(int i=0;i<9;++i){
            int w=v^(1<<i),d=degree[w];
            if(used[w] && d==(delta>0?1:2)) block(w,delta);
            if(used[w] && d==(delta>0?2:3)) over+=delta;
            degree[w]+=delta;
        }
    }

    void connected(){
        int start=-1;
        for(int i=0;i<512;++i) if(used[i]){
            if(degree[i]==0) return;
            if(degree[i]==1) start=i;
        }
        if(start<0) return;
        vector<int> path;
        int prev=-1,v=start;
        while(v>=0){
            path.push_back(v);
            int next=-1;
            for(int i=0;i<9;++i){
                int w=v^(1<<i);
                if(used[w] && w!=prev){next=w;break;}
            }
            prev=v;v=next;
        }
        if(int(path.size())==size) answer=path;
    }

    void add_sites(const vector<int>& candidates,int start){
        ++expanded;
        if(size>=target) connected();
        for(int i=start;i<int(candidates.size()) && answer.empty();++i){
            if(size+int(candidates.size())-i<target) break;
            int v=candidates[i];
            if(degree[v]>2 || blocked[v]) continue;
            alter(v,1);add_sites(candidates,i+1);alter(v,-1);
        }
    }

    void omitted(int left,int start){
        ++retained;
        vector<int> candidates;
        for(int v:fresh) if(degree[v]<=2 && !blocked[v]) candidates.push_back(v);
        if(size+int(candidates.size())>=target) add_sites(candidates,0);
        if(!left) return;
        for(int i=start;i<int(optional.size()) && answer.empty();++i){
            int v=optional[i];
            if(!used[v]) continue;
            alter(v,-1);omitted(left-1,i+1);alter(v,1);
        }
    }

    void repair(int left){
        if(!over){omitted(left,0);return;}
        if(!left) return;
        ++forced_branches;
        vector<int> conflict;
        for(int v=0;v<512;++v) if(used[v] && degree[v]>=3){
            conflict.push_back(v);
            for(int k=0;k<9 && conflict.size()<4;++k){
                int w=v^(1<<k);
                if(used[w]) conflict.push_back(w);
            }
            break;
        }
        for(int v:conflict){
            if(fixed[v] || !answer.empty()) continue;
            alter(v,-1);repair(left-1);alter(v,1);
        }
    }

    void run(){
        for(int v=0;v<512;++v) if(fixed[v]) alter(v,1);
        if(over) return;
        int must_omit=0;
        for(int v=256;v<512;++v){
            if(fixed[v]) continue;
            if(degree[v]>2 || blocked[v]){must_omit+=old[v];continue;}
            if(old[v]) optional.push_back(v);
            else fresh.push_back(v);
        }
        if(must_omit>allowance) return;
        for(int v:optional) alter(v,1);
        repair(allowance-must_omit);
    }
};

int main(){
    int id,target,k,n,m;
    while(std::cin>>id>>target>>k>>n>>m){
        Search search(target,k);
        for(int i=0,v;i<n;++i){std::cin>>v;search.fixed[v]=true;}
        for(int i=0,v;i<m;++i){std::cin>>v;search.old[v]=true;}
        search.run();
        std::cout<<id<<" "<<search.retained<<" "<<search.expanded<<" "<<search.forced_branches;
        for(int v:search.answer) std::cout<<" "<<v;
        std::cout<<"\n";
        if(!search.answer.empty() && target>=192) break;
    }
}
