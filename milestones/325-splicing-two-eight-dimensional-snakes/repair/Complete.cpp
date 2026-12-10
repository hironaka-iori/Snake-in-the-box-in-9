// Every induced forest of sufficient size, followed by one necessary joining
// condition on its endpoints. Any remaining forest is passed to the exact joiner.
#define main relaxation_entry
#include "../forest.cpp"
#undef main
#include <climits>
#include <cstring>
#include <functional>

struct Layout {
    int part[198],deg[198]={},size[198]={},endpoint[198][2],ends[198]={};
    int count=0,vertices=0;
};

struct Complete: Forest {
    int ids[512],rank,shift,limit;
    bool keep[198]={};
    unsigned long long visits=0,feasible=0,blocked=0,disconnected=0,passed=0;
    FILE* out;HANDLE supervisor;

    void tick(){
        if((++visits&8191)==0 && WaitForSingleObject(supervisor,0)!=WAIT_TIMEOUT)std::exit(3);
    }
    void layout(Layout& a)const {
        std::fill(a.part,a.part+198,-1);
        for(int i=0;i<198;i++)if(!gone[i] && a.part[i]<0){
            int c=a.count++,queue[198],n=1;queue[0]=i;a.part[i]=c;
            for(int j=0;j<n;j++){
                int v=queue[j];
                for(int k=0;k<degree[v];k++){
                    int w=adjacency[v][k];if(gone[w])continue;
                    a.deg[v]++;
                    if(a.part[w]<0){a.part[w]=c;queue[n++]=w;}
                }
                if(a.deg[v]<=1)a.endpoint[c][a.ends[c]++]=v;
                if(a.deg[v]>2 || a.ends[c]>2)std::abort();
            }
            a.size[c]=n;a.vertices+=n;
        }
    }
    int contact(int x,const Layout& a,int* cached)const{
        if(cached[x]!=-2)return cached[x];
        int adjacent=0,parts=0;
        for(int b=0;b<9;b++){
            int j=ids[x^(1<<b)];if(j<0 || gone[j])continue;
            if(++adjacent>2 || a.deg[j]==2)return cached[x]=-1;
            parts|=1<<a.part[j];
        }
        return cached[x]=parts;
    }
    void endpoint_condition(const Layout& a){
        feasible++;
        int links[16]={},cache[512];std::fill(cache,cache+512,-2);
        int maxStrip=allowance-a.count+2;
        for(int c=0;c<a.count && a.count>1;c++){
            int q[512],depth[512],n=0;bool seen[512]={};
            for(int e=0;e<a.ends[c];e++){
                int x=endpoint[a.endpoint[c][e]];
                for(int b=0;b<9;b++){
                    int v=x^(1<<b);
                    if(ids[v]>=0 || seen[v] || contact(v,a,cache)<0)continue;
                    q[n]=v;depth[n++]=1;seen[v]=true;
                }
            }
            if(!n){blocked++;return;}
            for(int j=0;j<n;j++){
                int v=q[j];links[c]|=contact(v,a,cache);
                if(depth[j]>=maxStrip)continue;
                for(int b=0;b<9;b++){
                    int w=v^(1<<b);
                    if(ids[w]>=0 || seen[w] || contact(w,a,cache)<0)continue;
                    seen[w]=true;q[n]=w;depth[n++]=depth[j]+1;
                }
            }
            if((links[c]&~(1<<c))==0){disconnected++;return;}
        }
        int reached=1;
        for(int i=0;i<a.count;i++)for(int j=0;j<a.count;j++)if(reached&(1<<j))reached|=links[j];
        if(reached!=(1<<a.count)-1){disconnected++;return;}
        passed++;
        if(passed<=10000){
            std::fprintf(out,"F %d %d",rank,shift);
            for(int v=0;v<198;v++)if(gone[v])std::fprintf(out," %d",endpoint[v]);
            std::fputc('\n',out);
        }
    }
    void forests(int budget){
        tick();Layout a;layout(a);
        int value[198],smallest=INT_MAX,cycle=-1;
        for(int c=0;c<a.count;c++){
            value[c]=a.size[c]-int(!a.ends[c]);
            if(!a.ends[c])cycle=c;
            smallest=(std::min)(smallest,a.size[c]);
        }
        std::sort(value,value+a.count,std::greater<int>());int upper=0;
        for(int i=0;i<(std::min)(limit,a.count);i++)upper+=value[i];
        if(upper<required)return;
        if(cycle<0 && a.count>limit){
            // At least one of the present components must be entirely absent.
            // Trying all feasible drops may visit an identical forest twice.
            for(int c=0;c<a.count;c++){
                if(a.size[c]>budget)continue;
                bool may=true;for(int v=0;v<198;v++)if(a.part[v]==c && keep[v])may=false;
                if(!may)continue;
                for(int v=0;v<198;v++)if(a.part[v]==c)gone[v]=true;
                forests(budget-a.size[c]);
                for(int v=0;v<198;v++)if(a.part[v]==c)gone[v]=false;
            }
            return;
        }
        if(cycle<0)endpoint_condition(a);
        if(!budget)return;
        // If all available component slots are occupied and no component can
        // disappear, every proper feasible subset omits at least one present tip.
        bool tipsOnly=cycle<0 && a.count==limit && smallest>budget;
        int used[198],n=0;
        for(int v=0;v<198;v++){
            if(gone[v]||keep[v]||(cycle>=0 && a.part[v]!=cycle)||(tipsOnly && a.deg[v]>1))continue;
            gone[v]=true;forests(budget-1);gone[v]=false;
            keep[v]=true;used[n++]=v;
        }
        for(int i=0;i<n;i++)keep[used[i]]=false;
    }
    void constraints(Mask active,int budget){
        tick();if(!active){forests(budget);return;}
        if(!budget)return;
        int lower=0;
        for(Mask m=active;m;m&=~conflicts[first_bit(m)])if(++lower>budget)return;
        int choice=first_bit(active),used[4],n=0;
        for(int v:sites[choice]){
            if(keep[v])continue;
            gone[v]=true;constraints(active&~hit[v],budget-1);gone[v]=false;
            keep[v]=true;used[n++]=v;
        }
        for(int j=0;j<n;j++)keep[used[j]]=false;
    }
};

int main(int argc,char** argv){
    if(argc!=4)return 2;
    int budget=std::atoi(argv[1]);
    FILE* out=std::fopen(argv[2],"w");
    HANDLE supervisor=OpenProcess(SYNCHRONIZE,FALSE,std::strtoul(argv[3],nullptr,10));
    if(!out || !supervisor || budget<1 || budget>10)return 2;
    int rank,shift;
    while(std::scanf("%d%d",&rank,&shift)==2){
        Complete f{};f.rank=rank;f.shift=shift;f.out=out;f.supervisor=supervisor;
        f.allowance=budget;f.limit=budget+1;f.required=193-budget;
        std::fill(f.ids,f.ids+512,-1);
        for(int i=0;i<198;i++){
            int v;if(std::scanf("%d",&v)!=1)return 2;
            f.ids[v]=i;f.endpoint[i]=v;
        }
        for(int i=0;i<198;i++)for(int b=0;b<9;b++){
            int w=f.ids[f.endpoint[i]^(1<<b)];if(w>i)f.add(i,w);
        }
        f.prepare();if(f.count>=64)return 2;
        f.constraints((Mask(1)<<f.count)-1,5+budget);
        std::fprintf(out,"S %d %d %llu %llu %llu %llu %llu\n",rank,shift,f.visits,f.feasible,
                     f.blocked,f.disconnected,f.passed);std::fflush(out);
    }
    std::fclose(out);CloseHandle(supervisor);return 0;
}
