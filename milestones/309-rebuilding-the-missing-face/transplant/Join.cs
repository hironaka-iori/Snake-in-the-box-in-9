using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

class Join {
    static int n,size,cap,caseNo,all,caseBest,globalBest,harvest;static long states;static bool capped,winner;
    static HashSet<string> high=new HashSet<string>();
    static int[][] pieces;static readonly int[] at=new int[512],near=new int[512],endOf=new int[512],path=new int[1024];
    static StreamWriter witnesses;
    static void Occupy(int v,int delta){at[v]+=delta;for(int a=0;a<n;a++)near[v^(1<<a)]+=delta;}
    static string Word(int from,int to){
        int[] rename=new int[n];int step=to>from?1:-1,next=0;
        char[] w=new char[Math.Abs(to-from)];
        for(int j=from,k=0;j!=to;j+=step,k++){
            int flip=path[j]^path[j+step],axis=0;while((1<<axis)!=flip)axis++;
            if(rename[axis]==0)rename[axis]=++next;w[k]=(char)(47+rename[axis]);
        }
        return new string(w);
    }
    static void Search(int lo,int hi,int used,bool left){
        if(winner || capped)return;
        if(++states>cap){capped=true;return;}
        int len=hi-lo;
        if(used==all){caseBest=Math.Max(caseBest,len);}
        bool keep=used==all && len>globalBest || len>=192;
        if(used==all && len>=harvest){
            string f=Word(lo,hi),r=Word(hi,lo);keep|=high.Add(String.CompareOrdinal(f,r)<=0?f:r);
        }
        if(keep){
            globalBest=Math.Max(globalBest,len);
            witnesses.WriteLine(caseNo+" "+used+" "+len+" "+String.Join(",",path.Skip(lo).Take(len+1)));
            witnesses.Flush();
        }
        if(len>=192){winner=true;return;}
        int tip=left?path[lo]:path[hi];
        if(left)Search(lo,hi,used,false);
        for(int a=0;a<n && !winner && !capped;a++){
            int v=tip^(1<<a);if(at[v]!=0 || near[v]>2)continue;
            int comp=-1,entry=-1;
            if(near[v]==2){
                for(int b=0;b<n;b++){
                    int u=v^(1<<b),id=endOf[u];
                    if(id>=1 && (used&(1<<id))==0){comp=id;entry=u;break;}
                }
                if(comp<0)continue;
            }
            int l=lo,r=hi;
            if(left)path[--l]=v;else path[++r]=v;
            int assigned=used;
            if(comp>=0){
                assigned|=1<<comp;int[] c=pieces[comp];
                for(int j=0;j<c.Length;j++){
                    int u=c[c[0]==entry?j:c.Length-j-1];
                    if(left)path[--l]=u;else path[++r]=u;
                }
            }
            Occupy(v,1);Search(l,r,assigned,left);Occupy(v,-1);
        }
    }
    static void Main(string[] args){
        n=int.Parse(args[1]);size=1<<n;cap=int.Parse(args[2]);globalBest=int.Parse(args[3]);harvest=int.Parse(args[6]);
        using(witnesses=new StreamWriter(args[4]))using(var summary=new StreamWriter(args[5])){
            foreach(string row in File.ReadAllLines(args[0])){
                pieces=row.Split('|').Select(r=>Array.ConvertAll(r.Split(','),int.Parse)).ToArray();all=(1<<pieces.Length)-1;
                for(int v=0;v<size;v++)endOf[v]=-1;
                for(int i=0;i<pieces.Length;i++){
                    int[] c=pieces[i];foreach(int v in c)Occupy(v,1);
                    endOf[c[0]]=endOf[c[c.Length-1]]=i;
                }
                var core=pieces[0];int lo=300,hi=lo+core.Length-1;Array.Copy(core,0,path,lo,core.Length);
                caseBest=-1;capped=false;states=0;Search(lo,hi,1,true);
                foreach(var c in pieces)foreach(int v in c)Occupy(v,-1);
                summary.WriteLine(caseNo+" "+states+" "+(capped?1:0)+" "+caseBest);caseNo++;
                if(winner)break;
            }
        }
    }
}
