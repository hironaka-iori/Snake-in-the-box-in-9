// Enumerate cube isometries and solve vertex deletion to a single induced path.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <intrin.h>
#define NOMINMAX
#define WIN32_LEAN_AND_MEAN
#include <windows.h>

constexpr int size_limit=200;
using Bits=std::array<uint64_t,4>;
HANDLE supervisor;

void check_supervisor() {
    // A resource-gate interruption terminates the Python supervisor. Its
    // native calculation must also stop before the next worker starts.
    if(WaitForSingleObject(supervisor,0)!=WAIT_TIMEOUT) std::exit(3);
}

struct Host {
    int n, required, vertex[size_limit], adjacent[size_limit][3], degree[size_limit]={};
    bool removed[size_limit]={}, mandatory[size_limit]={};
    int witness[size_limit], length=0;
    long long states=0;

    void extend(int v,int depth,int route[],bool used[],int touch[]) {
        states++;if((states&8191)==0) check_supervisor();
        route[depth++]=v;used[v]=true;
        if(depth>length) {length=depth;for(int i=0;i<depth;i++) witness[i]=vertex[route[i]];}
        for(int j=0;j<degree[v];j++) touch[adjacent[v][j]]++;
        for(int j=0;j<degree[v];j++) {int w=adjacent[v][j];
            if(!used[w]&&touch[w]==1) extend(w,depth,route,used,touch);
        }
        for(int j=0;j<degree[v];j++) touch[adjacent[v][j]]--;
        used[v]=false;
    }

    void longest() {
        int route[size_limit],touch[size_limit]={};bool used[size_limit]={};
        for(int v=0;v<n;v++) extend(v,0,route,used,touch);
    }

    void edge(int u,int v) {adjacent[u][degree[u]++]=v; adjacent[v][degree[v]++]=u;}

    int detached(int outside[]) const {
        int part[size_limit]={},parts=0,large=0;
        for(int start=0;start<n;start++) {
            if(removed[start]||part[start]) continue;
            int queue[size_limit],count=1;queue[0]=start;part[start]=++parts;
            for(int k=0;k<count;k++) {
                int v=queue[k];
                for(int j=0;j<degree[v];j++) {int w=adjacent[v][j];
                    if(!removed[w]&&!part[w]) {part[w]=parts;queue[count++]=w;}}
            }
            if(count>=required) large=parts;
        }
        // All targets exceed half the original donor union. Exactly one
        // component can be large enough to contain a feasible path.
        if(!large) return -1;
        int count=0;
        for(int v=0;v<n;v++) if(part[v]&&part[v]!=large) {
            if(mandatory[v]) return -1;
            outside[count++]=v;
        }
        return count;
    }

    bool terminal() {
        bool visited[size_limit]={};
        int all_mandatory=0;for(int v=0;v<n;v++) all_mandatory+=int(mandatory[v]);
        for(int start=0;start<n;start++) {
            if(removed[start]||visited[start]) continue;
            int queue[size_limit],count=1,tip=-1,local_mandatory=0,optional=-1;
            queue[0]=start;visited[start]=true;
            for(int i=0;i<count;i++) {
                int v=queue[i],neighbours=0;
                if(mandatory[v]) local_mandatory++;else optional=v;
                for(int j=0;j<degree[v];j++) {
                    int w=adjacent[v][j];if(removed[w]) continue;
                    neighbours++;
                    if(!visited[w]) {visited[w]=true;queue[count++]=w;}
                }
                if(neighbours<=1) tip=v;
            }
            bool cycle=tip<0;
            if(count-int(cycle)<required||local_mandatory!=all_mandatory||(cycle&&optional<0)) continue;
            int skip=cycle?optional:-1, previous=-1,current=tip;
            if(cycle) {
                for(int j=0;j<degree[skip];j++) if(!removed[adjacent[skip][j]]) {current=adjacent[skip][j];break;}
            }
            length=0;
            while(current>=0) {
                witness[length++]=vertex[current];int next=-1;
                for(int j=0;j<degree[current];j++) {
                    int w=adjacent[current][j];if(w!=previous&&w!=skip&&!removed[w]) next=w;
                }
                previous=current;current=next;
            }
            if(length!=count-int(cycle)) std::abort();
            return true;
        }
        return false;
    }

    bool search(int budget) {
        states++;
        if((states&8191)==0) check_supervisor();
        bool packed[size_limit]={};int lower_bound=0, choices[4], best=5;
        for(int v=0;v<n;v++) {
            if(degree[v]!=3||removed[v]) continue;
            const int *adj=adjacent[v];
            if(removed[adj[0]]||removed[adj[1]]||removed[adj[2]]) continue;
            int local[4]={v,adj[0],adj[1],adj[2]}, free[4], count=0;bool disjoint=true;
            for(int w:local) if(!mandatory[w]) {free[count++]=w;if(packed[w]) disjoint=false;}
            if(!count||budget==0) return false;
            if(disjoint) {
                if(++lower_bound>budget) return false;
                for(int i=0;i<count;i++) packed[free[i]]=true;
            }
            if(count<best) {best=count;std::copy(free,free+count,choices);}
        }
        if(best==5) return terminal();
        // Removing a donor neighbour can detach a long unbranched tail. The
        // whole tail then counts against the deletion budget.
        if(budget<n-required) {
            int outside[size_limit],count=detached(outside);
            if(count<0||count>budget) return false;
            if(count) {
                for(int j=0;j<count;j++) removed[outside[j]]=true;
                bool result=search(budget-count);
                for(int j=0;j<count;j++) removed[outside[j]]=false;
                return result;
            }
        }
        bool found=false;
        for(int i=0;i<best;i++) {
            int v=choices[i];removed[v]=true;found=search(budget-1);removed[v]=false;
            mandatory[v]=true;if(found) {best=i+1;break;}
        }
        for(int i=0;i<best;i++) mandatory[choices[i]]=false;
        return found;
    }
};

int main(int argc,char** argv) {
    if(argc!=10) return 2;
    int target=std::atoi(argv[1]), min_overlap=std::atoi(argv[2]), max_overlap=std::atoi(argv[3]);
    int begin=std::atoi(argv[4]),end=std::atoi(argv[5]);
    FILE* out=std::fopen(argv[6],"w");if(!out) return 2;
    int dim=std::atoi(argv[7]),cube=1<<dim;if(dim<2||dim>8) return 2;
    char audit=argv[8][0];
    supervisor=OpenProcess(SYNCHRONIZE,FALSE,std::strtoul(argv[9],nullptr,10));if(!supervisor)return 2;
    int a[100],b[100],na,nb; if(std::scanf("%d%d",&na,&nb)!=2) return 2;
    for(int i=0;i<na;i++) if(std::scanf("%d",a+i)!=1) return 2;
    for(int i=0;i<nb;i++) if(std::scanf("%d",b+i)!=1) return 2;
    if(na+nb>size_limit||2*(target+1)<=na+nb) return 2;
    int budget=na+nb-target-1;
    max_overlap=std::min(max_overlap,2*budget+1);
    Bits translations[256]={};int ai[256];std::fill(ai,ai+256,-1);
    for(int i=0;i<na;i++) {ai[a[i]]=i;
        for(int t=0;t<cube;t++) {int p=a[i]^t;translations[t][p>>6]|=uint64_t(1)<<(p&63);}}
    int perm[8]={0,1,2,3,4,5,6,7}, rank=0;
    int counts[101]={}, frames=0, successful=0,best_size=0;long long states=0;
    do {
        if(rank>=end) break;
        if(rank++<begin) continue;
        if((rank&127)==0) check_supervisor();
        int map[256]={};for(int v=1;v<cube;v++) {unsigned long j;_BitScanForward(&j,v);map[v]=map[v&(v-1)]|(1<<perm[j]);}
        Bits mask={};for(int i=0;i<nb;i++) {int v=map[b[i]];mask[v>>6]|=uint64_t(1)<<(v&63);}
        int old_frames=frames,old_success=successful;long long old_states=states;
        for(int t=0;t<cube;t++) {
            auto& fixed=translations[t];int overlap=0;
            for(int i=0;i<4;i++) overlap+=(int)__popcnt64(fixed[i]&mask[i]);
            counts[overlap]++;
            if(overlap<min_overlap||overlap>max_overlap) continue;
            frames++;
            Host g{};g.required=target+1;g.n=na+nb;
            for(int i=0;i<na;i++) {g.vertex[i]=a[i];if(i) g.edge(i-1,i);}
            for(int j=0;j<nb;j++) {int p=map[b[j]]^t,v=na+j;g.vertex[v]=cube+p;
                if(j) g.edge(v-1,v);if(ai[p]>=0) g.edge(ai[p],v);}
            bool found;
            if(audit=='L') {g.longest();found=g.length>=g.required;}
            else found=g.search(budget);
            if(found) {
                successful++;
                if(successful==1||g.length>best_size) {
                    best_size=g.length;
                    std::fprintf(out,"W %d %d %d",rank-1,t,g.length);
                    for(int i=0;i<g.length;i++) std::fprintf(out," %d",g.witness[i]);
                    std::fprintf(out,"\n");std::fflush(out);
                }
            }
            states+=g.states;
            if(audit=='F') std::fprintf(out,"F %d %d %d %d %lld\n",rank-1,t,overlap,int(found),g.states);
            if(audit=='L') std::fprintf(out,"L %d %d %d %d %lld\n",rank-1,t,overlap,g.length-1,g.states);
        }
        if(audit=='P'&&frames>old_frames) std::fprintf(out,"P %d %d %d %lld\n",rank-1,
            frames-old_frames,successful-old_success,states-old_states);
    } while(std::next_permutation(perm,perm+dim));
    std::fprintf(out,"S %d %d %lld\nH",frames,successful,states);
    for(int i=0;i<101;i++) std::fprintf(out," %d",counts[i]);
    std::fprintf(out,"\n");std::fclose(out);return 0;
}
