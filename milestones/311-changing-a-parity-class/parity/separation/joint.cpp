#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <intrin.h>
#include <iostream>
#include <numeric>
#include <vector>

using Mask=std::array<uint64_t,8>;
using Perm=std::array<int,9>;
struct Item { int id,shift; std::vector<int> points; Mask mask{}; };
struct Group { std::vector<Item> items; Item envelope; };
static int pc(uint64_t x) {return int(__popcnt64(x));}
static int common(const Mask& a,const Mask& b,int high,int part) {
    int k=part*4;high^=k;
    return pc(a[k]&b[high])+pc(a[k+1]&b[high^1])+pc(a[k+2]&b[high^2])+pc(a[k+3]&b[high^3]);
}
static std::array<Mask,64> allLow(const Mask& raw) {
    static const uint64_t select[]={0x5555555555555555ULL,0x3333333333333333ULL,0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,0x0000ffff0000ffffULL,0x00000000ffffffffULL};
    std::array<Mask,64> result;result[0]=raw;
    for(int bit=0;bit<6;bit++){int n=1<<bit;uint64_t m=select[bit];
        for(int h=0;h<n;h++)for(int j=0;j<8;j++){uint64_t x=result[h][j];result[h+n][j]=((x&m)<<n)|((x>>n)&m);}}
    return result;
}
static int pack(int x){return (x&255)|((pc(unsigned(x))&1)<<8);}
static int unpack(int x){return (x&255)|(((pc(unsigned(x&255))^(x>>8))&1)<<8);}
static void refresh(Item& v) {v.mask={};for(int x:v.points){x=pack(x);v.mask[x>>6]|=1ULL<<(x&63);}}
static std::pair<int,int> align(const Mask& a,const Item& b) {
    auto shifts=allLow(b.mask);int best=-1,chosen=0;
    for(int low=0;low<64;low++)for(int high=0;high<8;high++){int z=common(a,shifts[low],high,0)+common(a,shifts[low],high,1);if(z>best){best=z;chosen=low+(high<<6);}}
    return {best,chosen};
}
static int parity(int x){return pc(unsigned(x))&1;}
static int signedShift(int low,int from,int to){return low|((parity(low)^from^to)<<8);}
static std::vector<Group> group(std::vector<Item> pool,int maxUnion) {
    std::vector<Group> out;
    while(!pool.empty()){
        int ref=0,most=-1;
        for(int i=0;i<(int)pool.size();i++){int n=0;for(auto& p:pool)if(align(pool[i].mask,p).first>=161)n++;if(n>most){ref=i;most=n;}}
        Group g;g.items.push_back(pool[ref]);g.envelope=pool[ref];pool.erase(pool.begin()+ref);
        int count=192;
        while(!pool.empty()){
            int win=-1,z=-1,sh=0;
            for(int i=0;i<(int)pool.size();i++){auto h=align(g.envelope.mask,pool[i]);if(h.first>z){z=h.first;win=i;sh=h.second;}}
            if(count+192-z>maxUnion)break;
            Item a=pool[win];pool.erase(pool.begin()+win);a.shift=unpack(sh);
            for(int& v:a.points)v^=a.shift;refresh(a);for(int w=0;w<8;w++)g.envelope.mask[w]|=a.mask[w];g.items.push_back(a);count+=192-z;
        }
        g.envelope.points.clear();
        for(int x=0;x<512;x++)if((g.envelope.mask[x>>6]>>(x&63))&1)g.envelope.points.push_back(unpack(x));
        out.push_back(g);
    }
    return out;
}
static Mask permute(const std::vector<int>& pts,const int* map) {
    Mask out{};for(int x:pts){int v=pack(map[x]);out[v>>6]|=1ULL<<(v&63);}return out;
}
struct Result {
    int score=-1,left=-1,right=-1,shift=0,even=0,odd=0;Perm p{};
    void save(int n,int u,int v,int h,int e,int o,const Perm& pi) {
        if(n>score){score=n;left=u;right=v;shift=h;even=e;odd=o;p=pi;}
    }
};
static Result whole,balanced;
static long long passes=0,leaves=0,charts=0,perms=0;
static int report=-1;
struct Attaining {int maximum=0,shift=0,even=0,odd=0;long long count=0;Perm p{};};
static std::vector<Attaining> nearMatches(131*131);
static void search(const std::vector<Group>& left,const Group& right,const int* map,const Perm& perm){
    auto env=allLow(permute(right.envelope.points,map));
    std::vector<std::array<Mask,64>> variants;for(const auto& r:right.items)variants.push_back(allLow(permute(r.points,map)));
    for(const auto& G:left){
        charts+=512;
        for(int low=0;low<64;low++)for(int hi=0;hi<8;hi++){
            int threshold=report<0?whole.score:std::min(whole.score,report-1);
            int e=common(G.envelope.mask,env[low],hi,0),o=common(G.envelope.mask,env[low],hi,1);
            if(e+o<=threshold && std::min(e,o)<=balanced.score)continue;passes++;
            for(const auto& a:G.items){
                int ae=common(a.mask,env[low],hi,0),ao=common(a.mask,env[low],hi,1);
                if(ae+ao<=threshold && std::min(ae,ao)<=balanced.score)continue;
                for(int j=0;j<(int)right.items.size();j++){leaves++;
                    int e=common(a.mask,variants[j][low],hi,0),o=common(a.mask,variants[j][low],hi,1),n=e+o;
                    // The parity labels just counted refer to the pretranslated left donor.
                    if(parity(a.shift))std::swap(e,o);
                    int h=unpack(low+(hi<<6))^a.shift^map[right.items[j].shift];
                    whole.save(n,a.id,right.items[j].id,h,e,o,perm);
                    balanced.save(std::min(e,o),a.id,right.items[j].id,h,e,o,perm);
                    if(report>=0 && n>=report){auto& r=nearMatches[a.id*131+right.items[j].id];
                        if(n>r.maximum){r.maximum=n;r.count=0;r.even=e;r.odd=o;r.shift=h;r.p=perm;}
                        if(n==r.maximum)r.count++;}
                }
            }
        }
    }
}
static void write(std::ofstream& out,Result& r){
    out<<r.score<<" "<<r.left<<" "<<r.right<<" "<<r.shift<<" "<<r.even<<" "<<r.odd;for(int i:r.p)out<<" "<<i;out<<"\n";
}
int main(int argc,char** argv){
    std::ifstream in(argv[1]);int nleft,nright,cut=std::atoi(argv[3]),start=std::atoi(argv[4]),stop=std::atoi(argv[5]);in>>nleft>>nright;report=std::atoi(argv[6]);
    std::vector<Item> raw[2];
    for(int t=0;t<nleft+nright;t++){Item item{};in>>item.id;item.points.resize(192);for(int& x:item.points)in>>x;refresh(item);raw[t>=nleft].push_back(item);}
    auto left=group(raw[0],cut),right=group(raw[1],cut);Perm p={0,1,2,3,4,5,6,7,8};int rank=0;
    do{
        if(rank>=stop)break;
        if(rank++<start)continue;
        int map[512]={};for(int j=0;j<9;j++)for(int x=0;x<(1<<j);x++)map[x+(1<<j)]=map[x]|(1<<p[j]);
        for(const auto& g:right)search(left,g,map,p);perms++;
    }while(std::next_permutation(p.begin(),p.end()));
    std::ofstream out(argv[2]);write(out,whole);write(out,balanced);
    out<<perms<<" "<<charts<<" "<<passes<<" "<<leaves<<"\n";
    for(const auto* bank:{&left,&right}){for(const auto& g:*bank)out<<g.items.size()<<","<<g.envelope.points.size()<<" ";out<<"\n";}
    if(report>=0)for(int i=0;i<131;i++)for(int j=0;j<131;j++){
        const auto& r=nearMatches[i*131+j];if(!r.count)continue;
        out<<i<<" "<<j<<" "<<r.maximum<<" "<<r.count<<" "<<r.shift<<" "<<r.even<<" "<<r.odd;for(int k:r.p)out<<" "<<k;out<<"\n";
    }
}
