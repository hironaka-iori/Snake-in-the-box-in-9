using System;
using System.Linq;
using System.IO;
using System.Collections.Generic;

class Directed {
    static int[] weights=new int[512],powers=Enumerable.Range(0,9).Select(i=>1<<i).ToArray();
    static int[] perm=new int[9];
    static long charts,possible,visited,solutions,permutations,maps;
    static string type;
    static int[] image=new int[512];
    static int lo,hi,steps=0;
    static bool halt;
    static StreamWriter output;
    static Walk[] walks;

    class Walk {
        public int[] seq,at,seen,queue;int a,b,tick=0;
        public Walk(string line) {
            seq=Array.ConvertAll(line.Split(','),int.Parse);at=Enumerable.Repeat(-1,512).ToArray();
            for(int i=0;i<seq.Length;i++)at[seq[i]]=i;
            int ct=0;
            for(int i=0;i<seq.Length;i++)for(int j=i+2;j<seq.Length;j++)if(weights[seq[i]^seq[j]]==1){a=i;b=j;ct++;}
            if(ct!=1)throw new Exception("Expected exactly one chord");
            seen=new int[seq.Length];queue=new int[seq.Length];
        }
        bool Reach(int start,int forbidden,int shift,out int[] witness) {
            witness=null;if(weights[(image[seq[start]]^shift)^seq[forbidden]]<=1)return false;
            possible++;tick++;int head=0,tail=1;queue[0]=start;seen[start]=tick;
            while(head<tail){
                int i=queue[head++],y=image[seq[i]]^shift;visited++;
                for(int j=i-1;j<=i+1;j+=2) {
                    if(j<0||j>=seq.Length||seen[j]==tick||weights[y^seq[j]]==1)continue;
                    if(j==forbidden)return false;seen[j]=tick;queue[tail++]=j;
                }
                for(int k=-1;k<9;k++){
                    int z=k<0?y:y^(1<<k),j=at[z];
                    if(j<0||Math.Abs(j-i)<=1||seen[j]==tick||(i==start && j==forbidden))continue;
                    if(j==forbidden)return false;seen[j]=tick;queue[tail++]=j;
                }
            }
            witness=new int[seq.Length];
            for(int i=0;i<seq.Length;i++)witness[i]=seen[i]==tick?image[seq[i]]^shift:seq[i];
            return true;
        }
        public bool Check(int shift,out int[] witness) {
            return Reach(a,b,shift,out witness)||Reach(b,a,shift,out witness);
        }
    }

    static bool CycleType() {
        var seen=new bool[9];var sizes=new List<int>();
        for(int i=0;i<9;i++){if(seen[i])continue;int x=i,len=0;do{seen[x]=true;len++;x=perm[x];}while(x!=i);if(len>1)sizes.Add(len);}
        sizes.Sort();return type=="all"||(sizes.Count==0?"id":string.Join("",sizes))==type;
    }
    static void Permutations(int idx,int mask) {
        if(halt)return;
        if(idx<9) {
            for(int i=0;i<9;i++)if((mask&(1<<i))==0){perm[idx]=i;Permutations(idx+1,mask|(1<<i));}
            return;
        }
        if(!CycleType())return;
        long id=permutations++;if(id<lo||id>=hi)return;
        for(int v=1;v<512;v++){int w=v&(v-1);image[v]=image[w]|(1<<perm[Array.IndexOf(powers,v^w)]);}
        for(int h=0;h<512 && !halt;h++){
            if((weights[h]&1)!=0)continue;maps++;
            for(int n=0;n<walks.Length;n++) {
                int[] q;charts++;
                if(!walks[n].Check(h,out q))continue;
                solutions++;output.WriteLine(n+" "+string.Join(",",perm)+" "+h+" "+string.Join(",",q));output.Flush();
                if(solutions>=16){halt=true;break;}
            }
        }
    }
    public static void Main(string[] args) {
        for(int x=1;x<512;x++)weights[x]=1+weights[x&(x-1)];
        walks=File.ReadAllLines(args[0]).Select(s=>new Walk(s)).ToArray();
        type=args[2];lo=int.Parse(args[3]);hi=int.Parse(args[4]);
        using(output=new StreamWriter(args[1])){Permutations(0,0);output.WriteLine("TOTAL "+permutations+" "+maps+" "+charts+" "+possible+" "+visited+" "+solutions);}
    }
}
