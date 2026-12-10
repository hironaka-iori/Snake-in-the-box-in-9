// Enumerate large induced linear forests in two placed Carlson paths.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <intrin.h>
#include <windows.h>

using Mask=unsigned long long;
int first_bit(Mask v) { unsigned long n; _BitScanForward64(&n,v); return n; }
struct Forest {
    int endpoint[198], adjacency[198][3], degree[198]={}, count=0;
    int sites[64][4], allowance, required;
    Mask hit[198]={}, conflicts[64]={};
    bool gone[198]={};
    long long calls=0;
    std::array<int,198> example{};
    int used=0;
    void add(int u,int v) {adjacency[u][degree[u]++]=v;adjacency[v][degree[v]++]=u;}
    void prepare() {
        for(int v=0;v<198;v++) if(degree[v]==3) {
            sites[count][0]=v;
            std::copy(adjacency[v],adjacency[v]+3,sites[count]+1);
            for(int w:sites[count]) hit[w]|=Mask(1)<<count;
            count++;
        }
        for(int j=0;j<count;j++) for(int w:sites[j]) conflicts[j]|=hit[w];
    }
    bool leaf() {
        int label[198], sizes[198]={}, omit[198], parts=0;
        std::fill(label,label+198,-1);
        for(int i=0;i<198;i++) if(!gone[i] && label[i]<0) {
            int queue[198],n=1,sum=0;
            queue[0]=i;label[i]=parts;
            for(int j=0;j<n;j++) {
                int v=queue[j];
                for(int k=0;k<degree[v];k++) {
                    int w=adjacency[v][k];
                    if(gone[w]) continue;
                    sum++;
                    if(label[w]<0) {label[w]=parts;queue[n++]=w;}
                }
            }
            bool cycle=(sum==2*n);
            sizes[parts]=n-int(cycle);omit[parts]=cycle?i:-1;parts++;
        }
        int order[198];
        for(int j=0;j<parts;j++) order[j]=j;
        std::sort(order,order+parts,[&](int a,int b) {
            return sizes[a]!=sizes[b]?sizes[a]>sizes[b]:a<b;
        });
        int chosen=0;bool keep[198]={};
        for(int j=0;j<(std::min)(parts,allowance+1);j++) {
            chosen+=sizes[order[j]];keep[order[j]]=true;
        }
        if(chosen<required) return false;
        used=0;
        for(int i=0;i<198;i++) if(!gone[i] && keep[label[i]] && i!=omit[label[i]])
            example[used++]=endpoint[i];
        return true;
    }
    bool visit(Mask active,int budget) {
        calls++;
        if(!active) return leaf();
        if(budget==0) return false;
        int packing=0;
        for(Mask m=active;m;) {
            int j=first_bit(m);
            if(++packing>budget) return false;
            m &= ~conflicts[j];
        }
        int j=first_bit(active);
        for(int v:sites[j]) {
            gone[v]=true;
            if(visit(active & ~hit[v],budget-1)) return true;
            gone[v]=false;
        }
        return false;
    }
};

int main(int argc,char** argv) {
    if(argc!=6) return 2;
    int outside=std::atoi(argv[1]),begin=std::atoi(argv[2]),end=std::atoi(argv[3]);
    if(outside<1||outside>10) return 2;
    FILE* out=std::fopen(argv[4],"w");
    HANDLE parent=OpenProcess(SYNCHRONIZE,FALSE,std::strtoul(argv[5],nullptr,10));
    if(!out||!parent) return 2;
    int p[99],ids[256],permutation[8]={0,1,2,3,4,5,6,7},rank=0;
    Mask translations[256][4]={};
    std::fill(ids,ids+256,-1);
    for(int j=0;j<99;j++) {
        if(std::scanf("%d",p+j)!=1) return 2;
        ids[p[j]]=j;
        for(int t=0;t<256;t++) {
            int w=p[j]^t;translations[t][w/64]|=Mask(1)<<(w%64);
        }
    }
    while(rank<end) {
        if(rank>=begin) {
            if((rank%32)==0 && WaitForSingleObject(parent,0)!=WAIT_TIMEOUT) return 3;
            int map[256]={};
            for(int v=1;v<256;v++) map[v]=map[v&(v-1)]|(1<<permutation[first_bit(v)]);
            Mask occupied[4]={};
            for(int v:p) {int w=map[v];occupied[w/64]|=Mask(1)<<(w%64);}
            int examined=0,successful=0;long long states=0;
            for(int t=0;t<256;t++) {
                int intersection=0;
                for(int i=0;i<4;i++) intersection+=(int)__popcnt64(occupied[i]&translations[t][i]);
                if(intersection>2*(5+outside)+1) continue;
                examined++;
                Forest f{};f.allowance=outside;f.required=193-outside;
                for(int j=0;j<99;j++) {
                    int w=map[p[j]]^t;
                    f.endpoint[j]=p[j];f.endpoint[99+j]=256+w;
                    if(j) {f.add(j,j-1);f.add(99+j,98+j);}
                    if(ids[w]>=0) f.add(99+j,ids[w]);
                }
                f.prepare();
                if(f.count>=64) return 2;
                if(f.visit((Mask(1)<<f.count)-1,5+outside)) {
                    std::fprintf(out,"W %d %d %d %d",rank,t,intersection,f.used);
                    for(int j=0;j<f.used;j++) std::fprintf(out," %d",f.example[j]);
                    std::fputc('\n',out);successful++;
                }
                states+=f.calls;
            }
            if(examined) std::fprintf(out,"P %d %d %d %lld\n",rank,examined,successful,states);
        }
        rank++;
        if(!std::next_permutation(permutation,permutation+8)) break;
    }
    std::fclose(out);CloseHandle(parent);return 0;
}
