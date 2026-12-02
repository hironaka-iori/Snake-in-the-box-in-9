using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// A type records a parity-oriented disjoint union of paths in one private Q4.
partial class Colour {
    sealed class Fibre {
        public int[][] paths;
        public int masks, stabiliser;
        public long automorphisms;
        public bool Rigid { get { return (long)masks*automorphisms==192/stabiliser; } }
    }
    static readonly int[] prime={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149};
    static Dictionary<ulong,Fibre> local=new Dictionary<ulong,Fibre>();
    static int[] localCount=new int[128],runStart=new int[Max],runEnd=new int[Max],corner=new int[Max];
    static ulong[] signature=new ulong[128];
    static Fibre[] fibre=new Fibre[128];
    static int[] factorial={1,1,2,6,24,120,720,5040,40320};
    static long rejectedType,rejectedDirect,rejectedColour,unfinished,solutions,anchorChoices,colourStates,attempts;
    static int[] projected,full;
    static int nCharts,sourceIdx,cutIdx,moveDir;
    static StreamWriter log;
    static int Token(int length,int parity){return 2*length+(length%2)*parity;}
    static void SetUpFibre(){
        for(int mask=0;mask<(1<<16);mask++){
            var neighbours=new int[16][];bool ok=true;
            for(int v=0;v<16;v++)if((mask&(1<<v))!=0){
                var list=new List<int>();
                for(int a=0;a<4;a++)if((mask&(1<<(v^(1<<a))))!=0)list.Add(v^(1<<a));
                if(list.Count>2){ok=false;break;}neighbours[v]=list.ToArray();
            }
            if(!ok)continue;
            var paths=new List<int[]>();int remaining=mask;
            for(int v=0;v<16;v++)if((remaining&(1<<v))!=0 && neighbours[v].Length<=1){
                int prev=-1,z=v;var seq=new List<int>();
                while(z>=0){
                    seq.Add(z);remaining^=1<<z;int next=-1;
                    foreach(int w in neighbours[z])if(w!=prev)next=w;
                    prev=z;z=next;
                }
                paths.Add(seq.ToArray());
            }
            if(remaining!=0)continue;
            ulong key=1;long aut=1;var kinds=new int[35];int first=-1;
            foreach(int[] path in paths){
                int length=path.Length;int type=Token(length,pop[path[0]]&1);
                key*=(uint)prime[type];aut*=++kinds[type];
                if(length>=3 && length%2==1)aut*=2;
                if(first<0)first=path[0];
            }
            Fibre entry;
            if(!local.TryGetValue(key,out entry)){
                int stab=1;
                if(first<0)stab=192;
                else{
                    int[] profiles=new int[4];int step=0;
                    foreach(int[] path in paths)foreach(int v in path){
                        for(int a=0;a<4;a++)profiles[a]|=(((v^first)>>a)&1)<<step;
                        ++step;
                    }
                    foreach(var g in profiles.GroupBy(x=>x))stab*=factorial[g.Count()];
                }
                entry=new Fibre{paths=paths.ToArray(),stabiliser=stab,automorphisms=aut};
                local[key]=entry;
            }
            ++entry.masks;
        }
    }
    static bool Shapes(out int anchor){
        anchor=-1;int runs=0;
        Array.Clear(localCount,0,size);
        for(int b=0;b<size;b++)signature[b]=1;
        for(int i=0;i<count;){
            int b=baseSite[i],j=i+1;while(j<count && baseSite[j]==b)++j;
            int len=j-i;localCount[b]+=len;
            if(localCount[b]>16)return false;
            signature[b]*=(uint)prime[Token(len,(pop[b]+i)&1)];
            runStart[runs]=i;runEnd[runs++]=j;i=j;
        }
        for(int b=0;b<size;b++)if(localCount[b]>0){
            if(!local.TryGetValue(signature[b],out fibre[b]))return false;
            if(fibre[b].Rigid && (anchor<0 || localCount[b]>localCount[anchor]))anchor=b;
        }
        if(anchor<0)return true;
        int usedPaths=0;
        for(int r=0;r<runs;r++){
            int i=runStart[r],b=baseSite[i];if(b!=anchor)continue;
            int length=runEnd[r]-i, parity=(i+pop[b])&1;bool matched=false;
            for(int h=0;h<fibre[b].paths.Length;h++){
                int[] t=fibre[b].paths[h];if((usedPaths&(1<<h))!=0 || t.Length!=length)continue;
                bool back=(pop[t[0]]&1)!=parity;
                if(back && (pop[t[length-1]]&1)!=parity)continue;
                for(int d=0;d<length;d++)corner[i+d]=t[back?length-1-d:d];
                usedPaths|=1<<h;matched=true;break;
            }
            if(!matched)throw new Exception("Unmatched fibre component");
        }return true;
    }
    static void Query(bool screenedOnly){
        ++attempts;int anchor;
        if(!Shapes(out anchor)){++rejectedType;return;}
        if(screenedOnly)return;
        if(!Graph4()){++rejectedDirect;return;}
        for(int i=0;i<classes;i++)domAt[0,i]=255;
        if(anchor>=0){
            ++anchorChoices;
            for(int i=0;i<count;i++)if(baseSite[i]==anchor){
                int u=positionClass[i];domAt[0,u]&=1<<(corner[i]&7);
                if(domAt[0,u]==0){++rejectedDirect;return;}
            }
        }else {domAt[0,0]=1;if(firstPrivate>=0)domAt[0,firstPrivate]=1;}
        calls=0;exhausted=false;bool feasible=Assign4(0,-1);colourStates+=calls;
        if(!feasible){if(exhausted)++unfinished;else ++rejectedColour;return;}
        ++solutions;var q=new int[count];
        for(int i=0;i<count;i++){
            int x=label[positionClass[i]];
            q[i]=Inflate(baseSite[i],x|(((pop[x]+side[i])&1)<<3));
        }
        log.WriteLine("PATH "+sourceIdx+" "+axes+" "+cutIdx+" "+moveDir+" "+String.Join(",",q));log.Flush();stop=true;
    }
    public static void InsertMain(string[] args){
        n=int.Parse(args[1]);baseDim=n-4;size=1<<baseDim;limit=int.Parse(args[2]);
        int begin=int.Parse(args[3]),end=int.Parse(args[4]),low=int.Parse(args[5]),high=int.Parse(args[6]);
        string operation=args[7];bool screen=args[8]=="screen";bool ends=args[8]=="ends";
        for(int i=1;i<pop.Length;i++)pop[i]=pop[i>>1]+(i&1);
        Setup4();SetUpFibre();
        var donors=File.ReadAllLines(args[0]);
        using(log=new StreamWriter(args[9])){
            log.WriteLine("TYPES "+local.Count+" "+local.Values.Count(f=>f.Rigid));
            for(sourceIdx=begin;sourceIdx<end && !stop;sourceIdx++){
                full=Array.ConvertAll(donors[sourceIdx].Split(','),int.Parse);nCharts=0;
                attempts=rejectedType=rejectedDirect=rejectedColour=unfinished=solutions=anchorChoices=colourStates=0;
                for(axes=low;axes<=high && !stop;axes++)if(pop[axes]==4){
                    projected=new int[full.Length];++nCharts;
                    for(int i=0;i<full.Length;i++){
                        int j=0;for(int a=0;a<n;a++)if((axes&(1<<a))==0)projected[i]|=((full[i]>>a)&1)<<j++;
                    }
                    if(operation=="trace"){
                        count=full.Length;cutIdx=-1;moveDir=-1;Array.Copy(projected,baseSite,count);Query(screen);continue;
                    }
                    count=full.Length+1;
                    for(cutIdx=0;cutIdx<full.Length && !stop;cutIdx++){
                        if(ends && cutIdx!=0 && cutIdx!=full.Length-1)continue;
                        Array.Copy(projected,baseSite,cutIdx+1);
                        for(moveDir=-1;moveDir<baseDim && !stop;moveDir++){
                            int bit=moveDir<0?0:1<<moveDir;
                            for(int i=cutIdx;i<full.Length;i++)baseSite[i+1]=projected[i]^bit;
                            Query(screen);
                        }
                    }
                }
                log.WriteLine("ROW "+String.Join(" ",new long[]{sourceIdx,nCharts,attempts,rejectedType,rejectedDirect,rejectedColour,unfinished,solutions,anchorChoices,colourStates}));
                log.Flush();
            }
        }
    }
}
class InsertEntry {public static void Main(string[] args){Colour.InsertMain(args);}}
