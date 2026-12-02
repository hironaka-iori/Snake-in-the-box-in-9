using System;
using System.Linq;
using System.IO;

// Three label bits describe each parity class of Q4. Two corners of
// opposite parities are adjacent exactly when their labels differ in at most one bit.
partial class Colour {
    static readonly int[,] constraint=new int[Max,Max],support=new int[16,256],domAt=new int[Max,Max];
    static readonly int[] qdom=new int[Max*16],label=new int[Max],guide=new int[Max];
    const int Same=1,One=2,Two=4,Three=8;
    static int firstPrivate;
    static bool Add(int u,int v,int allowed){
        u=positionClass[u];v=positionClass[v];
        if(u==v)return (allowed&Same)!=0;
        int rel=constraint[u,v]&allowed;constraint[u,v]=constraint[v,u]=rel;
        return rel!=0;
    }
    static bool Graph4(){
        classes=0;firstPrivate=-1;
        for(int i=0;i<count;i++){
            side[i]=(i+pop[baseSite[i]])&1;
            if(i==0 || baseSite[i]==baseSite[i-1]){
                if(i!=0 && firstPrivate<0)firstPrivate=classes;
                classes++;
            }
            positionClass[i]=classes-1;
        }
        for(int i=0;i<classes;i++){
            degree[i]=0;for(int j=0;j<classes;j++)constraint[i,j]=15;
        }
        for(int i=0;i<size;i++)head[i]=-1;
        for(int i=0;i<count;i++){
            int x=baseSite[i];
            for(int j=head[x];j>=0;j=link[j]){
                int rel= side[i]==side[j] ? One|Two|Three : i==j+1 ? Same|One : Two|Three;
                if(!Add(i,j,rel))return false;
            }
            for(int a=0;a<baseDim;a++)for(int j=head[x^(1<<a)];j>=0;j=link[j])
                if(i!=j+1 && side[i]==side[j] && !Add(i,j,One|Two|Three))return false;
            link[i]=head[x];head[x]=i;
        }
        for(int i=0;i<classes;i++)for(int j=i+1;j<classes;j++)if(constraint[i,j]!=15){
            neighbours[i,degree[i]++]=j;neighbours[j,degree[j]++]=i;
        }
        return true;
    }
    static bool Assign4(int depth,int changed){
        if(++calls>limit){exhausted=true;return false;}
        int headQ=0,tail=0;
        if(changed<0){for(int i=0;i<classes;i++)qdom[tail++]=i;}else qdom[tail++]=changed;
        while(headQ<tail){
            int u=qdom[headQ++],d=domAt[depth,u];
            for(int k=0;k<degree[u];k++){
                int v=neighbours[u,k],before=domAt[depth,v];
                int after=before&support[constraint[u,v],d];
                if(after==0)return false;
                if(after!=before){domAt[depth,v]=after;qdom[tail++]=v;}
            }
        }
        int best=-1,bestScore=-100000;
        for(int i=0;i<classes;i++){
            int options=pop[domAt[depth,i]];
            if(options<=1)continue;
            int score=degree[i]-Max*options;
            if(score>bestScore){best=i;bestScore=score;}
        }
        if(best<0){
            for(int i=0;i<classes;i++){
                int h=0;while((domAt[depth,i]&(1<<h))==0)h++;label[i]=h;
            }return true;
        }
        int choices=domAt[depth,best];
        for(int z=0;z<8;z++)if((choices&(1<<z))!=0){
            for(int i=0;i<classes;i++)domAt[depth+1,i]=domAt[depth,i];
            domAt[depth+1,best]=1<<z;
            if(Assign4(depth+1,best))return true;
            if(exhausted)return false;
        }
        return false;
    }
    static void Setup4(){
        for(int rel=1;rel<16;rel++)for(int d=1;d<256;d++)
            for(int a=0;a<8;a++)if((d&(1<<a))!=0)for(int b=0;b<8;b++)
                if((rel&(1<<pop[a^b]))!=0)support[rel,d]|=1<<b;
    }
    static void Solve4(){
        ++tries;if(!Graph4()){++loops;return;}
        for(int i=0;i<classes;i++)domAt[0,i]=255;
        domAt[0,0]=1;if(firstPrivate>=0)domAt[0,firstPrivate]=1;
        calls=0;exhausted=false;bool ok=Assign4(0,-1);nodes+=calls;
        if(!ok){if(exhausted)++unknown;else ++failed;return;}
        ++success;int[] path=new int[count];
        for(int i=0;i<count;i++){
            int x=label[positionClass[i]];
            path[i]=Inflate(baseSite[i],x|(((pop[x]+side[i])&1)<<3));
        }
        output.WriteLine("PATH "+source+" "+axes+" "+at+" "+other+" "+axis+" "+String.Join(",",path));
        output.Flush();if(mode!="baseline")stop=true;
    }
}
