using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// An ordered triple fixes the translation. Equal two-bit signatures specify
// exactly which source and target coordinates may be paired by a permutation.
class Holes {
    class Chart {
        public int Id,Sum,A,B,C;
        public int[] Main,Return;
        public bool[] Used=new bool[256];
    }
    class Counts { public long Assign,Triples,Maps,Accepted; }
    static readonly int[] fact={1,1,2,6,24,120,720,5040,40320};
    static int[] pop=new int[256],logbit=new int[256];
    static byte[][] map=new byte[40320][],axis=new byte[40320][];
    static Dictionary<uint,int[]> cache=new Dictionary<uint,int[]>();
    static List<Chart>[] index=new List<Chart>[729];
    static Dictionary<int,int> sums=new Dictionary<int,int>();
    static SortedDictionary<int,Counts> hist=new SortedDictionary<int,Counts>();
    static Dictionary<int,string> examples=new Dictionary<int,string>();
    static int floor,best=-1; static string trimmed="";
    static int[] Parse(string s){return s.Split(',').Select(int.Parse).ToArray();}
    static bool Next(int[] p){
        int i=6;while(i>=0 && p[i]>=p[i+1])i--;
        if(i<0)return false;
        int j=7;while(p[j]<=p[i])j--;
        int t=p[i];p[i]=p[j];p[j]=t;Array.Reverse(p,i+1,7-i);return true;
    }
    static void Tables(){
        for(int i=0;i<8;i++)logbit[1<<i]=i;
        for(int i=1;i<256;i++)pop[i]=1+pop[i&(i-1)];
        int[] p=Enumerable.Range(0,8).ToArray();int rank=0;
        do{
            var lut=new byte[256];
            for(int x=1;x<256;x++)lut[x]=(byte)(lut[x&(x-1)]^(1<<p[logbit[x&-x]]));
            map[rank]=lut;axis[rank++]=p.Select(i=>(byte)i).ToArray();
        }while(Next(p));
        if(rank!=40320)throw new Exception("permutations");
    }
    static int Signature(int a,int b,int c){
        return (pop[a^b]*9+pop[a^c])*9+pop[b^c];
    }
    static void Match(int k,int available,int rank,int[] permitted,List<int> output){
        if(k==8){output.Add(rank);return;}
        int choices=available&permitted[k];
        while(choices!=0){
            int b=choices&-choices;choices-=b;
            Match(k+1,available-b,rank+pop[available&(b-1)]*fact[7-k],permitted,output);
        }
    }
    static int[] Maps(int x,int y,int u,int v){
        uint key=(uint)(x|(y<<8)|(u<<16)|(v<<24));int[] found;
        if(cache.TryGetValue(key,out found))return found;
        var masks=new int[4];
        for(int b=0;b<8;b++)masks[((u>>b)&1)+2*((v>>b)&1)]|=1<<b;
        int[] allowed=new int[8];for(int b=0;b<8;b++)allowed[b]=masks[((x>>b)&1)+2*((y>>b)&1)];
        var ids=new List<int>();Match(0,255,0,allowed,ids);
        int expected=1;foreach(int m in masks)expected*=fact[pop[m]];
        if(ids.Count!=expected)throw new Exception("signature class cardinality");
        foreach(int id in ids)if(map[id][x]!=u || map[id][y]!=v)throw new Exception("permutation image");
        found=ids.ToArray();
        if(cache.Count>=20000)cache.Clear();
        cache[key]=found;return found;
    }
    static IEnumerable<int> Range(int a,int b){
        int sign=a<=b?1:-1;
        for(int i=a;;i+=sign){yield return i;if(i==b)yield break;}
    }
    static string Witness(int length,Chart ch,int donor,int gap,int holes,int tr,int perm,
                          int a,int b,int c,int d,int[] p){
        var lut=map[perm];var q=new List<int>(ch.Main);
        q.AddRange(Range(a,b).Select(j=>256+(tr^lut[p[j]])));
        q.AddRange(ch.Return);
        q.AddRange(Range(c,d).Select(j=>256+(tr^lut[p[j]])));
        if(q.Count!=length+1)throw new Exception("constructed length");
        return string.Join(" ",new[]{length,ch.Id,donor,gap,holes,tr,a,b,c,d})+" "+
               string.Join(",",axis[perm])+" "+string.Join(",",q);
    }
    static void Placement(int[] p,int donor,int i,int h,int a,int b,int c,int d) {
        if(a==b)return;
        int baseLength=p.Length+1-h;
        foreach(var group in sums){
            int len=baseLength+group.Key;
            if(len>=floor)hist[len].Assign+=group.Value;
        }
        var candidates=index[Signature(p[a],p[b],p[c])];
        if(candidates==null)return;
        int midStep=b>a?1:-1,tailStep=d>=c?1:-1;
        foreach(Chart ch in candidates){
            int len=baseLength+ch.Sum;
            if(len<floor)continue;
            Counts stat=hist[len];stat.Triples++;
            int[] maps=Maps(p[a]^p[b],p[a]^p[c],ch.A^ch.B,ch.A^ch.C);
            stat.Maps+=maps.Length;
            foreach(int k in maps){
                byte[] lut=map[k];int tr=ch.A^lut[p[a]];
                bool pass=true;
                for(int j=a+midStep;j!=b;j+=midStep)if(ch.Used[tr^lut[p[j]]]){pass=false;break;}
                if(!pass)continue;
                int end=c;
                while(end!=d){
                    int next=end+tailStep;
                    if(ch.Used[tr^lut[p[next]]])break;
                    end=next;
                }
                int length=len-Math.Abs(end-d);
                if(end==d){
                    stat.Accepted++;
                    if(!examples.ContainsKey(len))examples[len]=Witness(len,ch,donor,i,h,tr,k,a,b,c,d,p);
                }
                if(length>best){
                    best=length;trimmed=Witness(length,ch,donor,i,h,tr,k,a,b,c,end,p);
                }
            }
        }
    }
    static void Source(int[] p,int donor,int maxSum){
        int m=p.Length;
        for(int h=1; h<=m-2 && m+1-h+maxSum>=floor;h++){
            for(int i=1;i+h<m;i++){
                // Each fragment can be the bridge. Both endpoints of each
                // nontrivial bridge/terminal fragment can face the return.
                int[][] ends={new[]{0,i-1},new[]{i+h,m-1}};
                for(int s=0;s<2;s++){
                    int[] mid=ends[s],tail=ends[1-s];
                    if(mid[0]==mid[1])continue;
                    for(int j=0;j<2;j++)
                        for(int t=0;t<(tail[0]==tail[1]?1:2);t++)
                            Placement(p,donor,i,h,mid[j],mid[1-j],tail[t],tail[1-t]);
                }
            }
        }
    }
    static void Main(string[] args){
        floor=int.Parse(args[2]);Tables();int id=0;
        foreach(string line in File.ReadLines(args[0])){
            string[] parts=line.Split(' ');int[] p=Parse(parts[0]),r=Parse(parts[1]);
            foreach(int[] main in new[]{p,p.Reverse().ToArray()})
                foreach(int[] returned in new[]{r,r.Reverse().ToArray()}){
                    var ch=new Chart{Id=id,Main=main,Return=returned,Sum=main.Length+returned.Length-2,
                                     A=main[main.Length-1],B=returned[0],C=returned[returned.Length-1]};
                    foreach(int v in main.Concat(returned))ch.Used[v]=true;
                    int sig=Signature(ch.A,ch.B,ch.C);if(index[sig]==null)index[sig]=new List<Chart>();
                    index[sig].Add(ch);
                    if(!sums.ContainsKey(ch.Sum))sums[ch.Sum]=0;
                    sums[ch.Sum]++;
                }
            id++;
        }
        int maxSum=sums.Keys.Max(),f=0;
        foreach(string line in File.ReadLines(args[1])){
            int[] p=Parse(line);
            for(int l=floor;l<=p.Length+maxSum;l++)if(!hist.ContainsKey(l))hist[l]=new Counts();
            Source(p,f++,maxSum);
        }
        File.WriteAllLines(args[3],hist.Select(z=>z.Key+" "+z.Value.Assign+" "+z.Value.Triples+" "+z.Value.Maps+" "+z.Value.Accepted));
        List<string> records=examples.OrderBy(x=>x.Key).Select(x=>x.Value).ToList();
        if(best>=0 && !records.Contains(trimmed))records.Add(trimmed);
        File.WriteAllLines(args[4],records);
        Console.WriteLine("best after optional terminal trimming "+best);
    }
}
