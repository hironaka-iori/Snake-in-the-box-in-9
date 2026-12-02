using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

class Cross {
    class Node {public int v,face,depth;public Node[] next;}
    class Arm {
        public int id,reverse,sym;public int[] q,last=new int[512],suffix;
        public Arm(int id,int rev,int sym,int[] q){
            this.id=id;reverse=rev;this.sym=sym;this.q=q;suffix=new int[q.Length];
            for(int v=0;v<512;v++)last[v]=-1;
            int mask=0;
            for(int j=q.Length-1;j>=0;j--){mask|=faceBit[q[j]];suffix[j]=mask;}
            for(int j=0;j<q.Length;j++){int v=q[j];last[v]=j;for(int a=0;a<9;a++)last[v^(1<<a)]=j;}
        }
    }
    static int extra,minimum,minimumArm,leftID,leftRev,i;static int[] left,faceBit=new int[512],occupied=new int[512],near=new int[512],via=new int[16];
    static long nodes,proposals,geometric,withFace,pairings;static int max;static bool winner;
    static HashSet<string> unique=new HashSet<string>();static StreamWriter paths;
    static void Put(int v,int d){occupied[v]+=d;for(int a=0;a<9;a++)near[v^(1<<a)]+=d;}
    static Node Make(int tip,int f,int dep){
        Node t=new Node{v=tip,face=f,depth=dep};var kids=new List<Node>();
        if(dep<extra)for(int a=0;a<9;a++){
            int v=tip^(1<<a);if(occupied[v]!=0 || near[v]!=1 || v<32 && faceBit[v]==0)continue;
            Put(v,1);kids.Add(Make(v,f|faceBit[v],dep+1));Put(v,-1);
        }
        t.next=kids.ToArray();return t;
    }
    static string Normal(int[] seq,bool reverse){
        int[] map=new int[9];int next=0;char[] w=new char[seq.Length-1];
        for(int k=0;k<w.Length;k++){
            int j=reverse?w.Length-1-k:k,v=seq[j]^seq[j+1],a=0;
            while((1<<a)!=v)a++;if(map[a]==0)map[a]=++next;w[k]=(char)(47+map[a]);
        }
        return new string(w);
    }
    static void Visit(Node t,int prior,Arm b){
        if(winner || i+extra+b.q.Length-1-prior<minimum)return;
        nodes++;int j=b.last[t.v],d=t.depth;
        if(d>0)via[d-1]=t.v;
        if(j>prior && t.v!=b.q[j] && b.q.Length-1-j>=minimumArm){
            proposals++;int len=i+d+b.q.Length-j;
            if(len>=minimum){geometric++;
                if((t.face|b.suffix[j])==65535 || len>=192){
                    withFace++;var outq=new int[len+1];Array.Copy(left,outq,i+1);
                    Array.Copy(via,0,outq,i+1,d);Array.Copy(b.q,j,outq,i+1+d,b.q.Length-j);
                    string f=Normal(outq,false),r=Normal(outq,true),key=String.CompareOrdinal(f,r)<0?f:r;
                    if(unique.Add(key)){
                        max=Math.Max(max,len);
                        paths.WriteLine(String.Join(" ",new int[]{len,leftID,leftRev,i,b.id,b.reverse,b.sym,j,d,(t.face|b.suffix[j])==65535?1:0})+" "+String.Join(",",outq));
                        if(len>=192){paths.Flush();winner=true;}
                    }
                }
            }
        }
        int next=Math.Max(prior,j);foreach(Node child in t.next)Visit(child,next,b);
    }
    static void Main(string[] args){
        int[][] input=File.ReadAllLines(args[0]).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();
        int[][] maps=File.ReadAllLines(args[1]).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();
        int[] F=Array.ConvertAll(File.ReadAllText(args[2]).Split(','),int.Parse);
        for(int k=0;k<16;k++)faceBit[F[k]]=1<<k;
        extra=int.Parse(args[3]);minimum=int.Parse(args[4]);minimumArm=int.Parse(args[7]);var right=new List<Arm>();
        for(int k=0;k<input.Length;k++)for(int m=0;m<maps.Length;m++)for(int rev=0;rev<2;rev++){
            var q=input[k].Select(v=>maps[m][v]).ToArray();if(rev>0)Array.Reverse(q);right.Add(new Arm(k,rev,m,q));
        }
        using(paths=new StreamWriter(args[5])){
            for(leftID=0;leftID<input.Length && !winner;leftID++)for(leftRev=0;leftRev<2 && !winner;leftRev++){
                left=(int[])input[leftID].Clone();if(leftRev>0)Array.Reverse(left);int covered=0;
                var trees=new Node[left.Length];Array.Clear(near,0,512);Array.Clear(occupied,0,512);
                for(i=0;i<left.Length;i++){int v=left[i];Put(v,1);covered|=faceBit[v];if(i>=minimumArm)trees[i]=Make(v,covered,0);}
                foreach(Arm b in right){
                    pairings++;int prior=-1;
                    for(i=0;i<left.Length && !winner;i++){if(trees[i]!=null)Visit(trees[i],prior,b);prior=Math.Max(prior,b.last[left[i]]);}
                    if(winner)break;
                }
            }
        }
        File.WriteAllText(args[6],String.Join(" ",new long[]{pairings,nodes,proposals,geometric,withFace,unique.Count,max,winner?1:0}));
    }
}
