using System;
using System.Linq;
using System.IO;
using System.Collections.Generic;

class Bidirectional {
    static int[] weights=new int[512],powers=Enumerable.Range(0,9).Select(i=>1<<i).ToArray();
    static int[] perm=new int[9];
    static long charts,possible,visited,solutions,permutations,maps;
    static string type;
    static int[] image=new int[512];
    static int lo,hi;
    static int[] inverseImage=new int[512],inversePerm=new int[9];
    static bool inverseReduce;static long inverseSkipped;
    static bool halt;
    static StreamWriter output;
    static Walk[] walks;

    class Walk {
        public int[] seq,at,seen,forward,backward; int[][] contacts; int a,b,tick=0;
        public Walk(string line) {
            seq=Array.ConvertAll(line.Split(','),int.Parse);at=Enumerable.Repeat(-1,512).ToArray();
            for(int i=0;i<seq.Length;i++)at[seq[i]]=i;
            int ct=0;
            for(int i=0;i<seq.Length;i++)for(int j=i+2;j<seq.Length;j++)if(weights[seq[i]^seq[j]]==1){a=i;b=j;ct++;}
            if(ct!=1)throw new Exception("Expected exactly one chord");
            seen=new int[seq.Length];forward=new int[seq.Length];backward=new int[seq.Length];
            contacts=new int[512][];
            for(int y=0;y<512;y++){
                var old=new List<int>();if(at[y]>=0)old.Add(at[y]);
                for(int k=1;k<512;k<<=1)if(at[y^k]>=0)old.Add(at[y^k]);
                contacts[y]=old.ToArray();
            }
        }
        bool Reach(int start,int forbidden,int shift,int inverseShift,out int[] witness) {
            witness=null;if(weights[(image[seq[start]]^shift)^seq[forbidden]]<=1)return false;
            possible++;tick++;int front=0,ftail=1,back=0,btail=1;
            forward[0]=start;backward[0]=forbidden;seen[start]=tick;seen[forbidden]=-tick;
            while(front<ftail && back<btail) {
                bool positive=ftail-front<=btail-back;int sign=positive?tick:-tick;
                int[] wave=positive?forward:backward;
                int i=positive?forward[front++]:backward[back++];
                int y=positive?(image[seq[i]]^shift):(inverseImage[seq[i]]^inverseShift);
                int next=positive?ftail:btail;visited++;
                for(int j=i-1;j<=i+1;j+=2) {
                    if(j<0||j>=seq.Length||seen[j]==sign||weights[y^seq[j]]==1)continue;
                    if(seen[j]==-sign)return false;seen[j]=sign;wave[next++]=j;
                }
                foreach(int j in contacts[y]){
                    if(Math.Abs(j-i)<=1||seen[j]==sign||(i==start&&j==forbidden)||(j==start&&i==forbidden))continue;
                    if(seen[j]==-sign)return false;seen[j]=sign;wave[next++]=j;
                }
                if(positive)ftail=next;else btail=next;
            }
            bool forwardClosed=front==ftail;witness=new int[seq.Length];
            for(int i=0;i<seq.Length;i++) {
                bool move=forwardClosed?seen[i]==tick:seen[i]!=-tick;
                witness[i]=move?image[seq[i]]^shift:seq[i];
            }
            return true;
        }
        public bool Check(int shift,out int[] witness) {
            int h=inverseImage[shift];return Reach(a,b,shift,h,out witness)||Reach(b,a,shift,h,out witness);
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
        for(int j=0;j<9;j++)inversePerm[perm[j]]=j;
        int compare=0;for(int j=0;j<9 && compare==0;j++)compare=perm[j].CompareTo(inversePerm[j]);
        if(inverseReduce && compare>0){inverseSkipped+=256;return;}
        for(int v=1;v<512;v++){int w=v&(v-1),axis=Array.IndexOf(powers,v^w);image[v]=image[w]|(1<<perm[axis]);inverseImage[v]=inverseImage[w]|(1<<inversePerm[axis]);}
        for(int h=0;h<512 && !halt;h++){
            if((weights[h]&1)!=0)continue;
            if(inverseReduce && compare==0 && h>inverseImage[h]){inverseSkipped++;continue;}
            maps++;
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
        inverseReduce=args[5]=="inverse";type=args[2];lo=int.Parse(args[3]);hi=int.Parse(args[4]);
        using(output=new StreamWriter(args[1])){Permutations(0,0);output.WriteLine("TOTAL "+permutations+" "+maps+" "+charts+" "+possible+" "+visited+" "+solutions+" "+inverseSkipped);}
    }
}
