using System;
using System.Linq;
using System.IO;
using System.Collections.Generic;

class Regions {
 class Part {
   public List<int> a=new List<int>(),b=new List<int>();
   public Dictionary<int,int> change=new Dictionary<int,int>();
   public int gain,endsA,endsB;
 }
 static int[,] nb=new int[512,9];
 static int[] A=new int[512],B=new int[512],ix=new int[512],cur=new int[512],cids=new int[512],queue=new int[512];
 static bool[] touchRow=new bool[512],actual=new bool[512],chosen=new bool[512];
 static List<int> common=new List<int>();static List<Part> pcs=new List<Part>();
 static sbyte[,] lower=new sbyte[514,512],upper=new sbyte[514,512];
 static int[] gainMax=new int[514],endMin=new int[514];
 static int count,rows,floor,nodeCap,maxSaved,best,first,second,perm,nCommon;
 static int[] parentA,parentB;static StreamWriter wr;
 static long visited,calls,pairs,caps,leaves,csums,emitted,rawPaths,nontrivial;static int ceiling;static long over;
 static bool timed,stop;static HashSet<ulong> published=new HashSet<ulong>();
 static void Delta(Part part,int v,int d){int x;part.change.TryGetValue(v,out x);part.change[v]=x+d;}
 static void Build(){
    common.Clear();pcs.Clear();Array.Clear(touchRow,0,512);
    for(int i=0;i<512;i++){ix[i]=-1;cids[i]=-1;if(A[i]!=0 && B[i]!=0)common.Add(i);}
    for(int i=0;i<512;i++)if((A[i]!=0)!=(B[i]!=0) && cids[i]<0){
       var p=new Part();int id=pcs.Count;pcs.Add(p);int s=0,t=1;queue[0]=i;cids[i]=id;
       while(s<t){
          int z=queue[s++];bool inA=A[z]!=0;(inA?p.a:p.b).Add(z);
          if(inA && A[z]==1)p.endsA++;
          if(!inA && B[z]==1)p.endsB++;
          for(int j=0;j<9;j++){
            int v=nb[z,j];if(A[v]!=0 && B[v]!=0){Delta(p,v,inA?-1:1);continue;}
            if(((A[v]!=0)!=(B[v]!=0)) && cids[v]<0){cids[v]=id;queue[t++]=v;}
          }
       }
       p.gain=p.b.Count-p.a.Count;
       foreach(var r in p.change.Where(r=>r.Value==0).ToArray())p.change.Remove(r.Key);
       foreach(var r in p.change)touchRow[r.Key]=true;
    }
    pcs.Sort((x,y)=>(y.change.Count+2*Math.Abs(y.gain)).CompareTo(x.change.Count+2*Math.Abs(x.gain)));
    count=pcs.Count;rows=0;
    foreach(int v in common)if(touchRow[v]){ix[v]=rows;cur[rows++]=A[v];}
    for(int j=0;j<rows;j++)lower[count,j]=upper[count,j]=0;
    gainMax[count]=endMin[count]=0;
    for(int k=count-1;k>=0;k--){
      var p=pcs[k];gainMax[k]=gainMax[k+1]+Math.Max(0,p.gain);endMin[k]=endMin[k+1]+Math.Min(p.endsA,p.endsB);
      for(int j=0;j<rows;j++){lower[k,j]=lower[k+1,j];upper[k,j]=upper[k+1,j];}
      foreach(var r in p.change){int j=ix[r.Key];lower[k,j]+=(sbyte)Math.Min(0,r.Value);upper[k,j]+=(sbyte)Math.Max(0,r.Value);}
    }
 }
 static void Save(int size){
   leaves++;Array.Clear(actual,0,512);foreach(int v in common)actual[v]=true;
   for(int i=0;i<count;i++)foreach(int v in (chosen[i]?pcs[i].b:pcs[i].a))actual[v]=true;
   int end=-1;for(int i=0;i<512 && end<0;i++)if(actual[i]){int d=0;for(int j=0;j<9;j++)if(actual[nb[i,j]])d++;if(d==1)end=i;}
   if(end<0)return;
   var path=new int[size];int t=0,prev=-1;
   while(end>=0){
     path[t++]=end;int next=-1;for(int a=0;a<9;a++){int v=nb[end,a];if(v!=prev && actual[v]){next=v;break;}}
     prev=end;end=next;
   }
   if(t!=size)return;rawPaths++;int edges=size-1;
   if(emitted>=maxSaved && edges<=best)return;
   ulong h=0;for(int i=0;i<512;i++)if(actual[i])h=unchecked(h*1000003UL+(ulong)(i+1));
   if(!published.Add(h))return;emitted++;best=Math.Max(best,edges);
   wr.WriteLine("PATH "+first+" "+second+" "+perm+" "+String.Join(",",path));wr.Flush();if(edges>=192)stop=true;
 }
 static void Search(int pos,int size,int ends){
   if(++calls>nodeCap){timed=true;return;}
   if(size+gainMax[pos]-1<floor || ends+endMin[pos]>2)return;
   int forced=ends+endMin[pos];
   for(int j=0;j<rows;j++){
     if(cur[j]+lower[pos,j]>2 || cur[j]+upper[pos,j]<1)return;
     if(cur[j]+upper[pos,j]==1)forced++;
   }
   if(forced>2)return;
   if(pos==count){if(forced==2)Save(size);return;}
   var p=pcs[pos];
   for(int i=0;i<2 && !timed && !stop;i++){
     bool flip=(p.gain>0)==(i==0);chosen[pos]=flip;
     if(flip)foreach(var r in p.change)cur[ix[r.Key]]+=r.Value;
     Search(pos+1,size+(flip?p.gain:0),ends+(flip?p.endsB:p.endsA));
     if(flip)foreach(var r in p.change)cur[ix[r.Key]]-=r.Value;
   }
 }
 public static void Main(string[] args){
   var bank=File.ReadAllLines(args[0]).Select(x=>Array.ConvertAll(x.Split(','),int.Parse)).ToArray();
   var maps=File.ReadAllLines(args[1]).Select(x=>Array.ConvertAll(x.Split(','),int.Parse)).ToArray();
   floor=int.Parse(args[3]);nodeCap=int.Parse(args[4]);maxSaved=int.Parse(args[5]);best=bank.Max(q=>q.Length-1);int minCommon=int.Parse(args[6]);
   int start=int.Parse(args[7]),finish=Math.Min(bank.Length,int.Parse(args[8]));
   for(int v=0;v<512;v++)for(int j=0;j<9;j++)nb[v,j]=v^(1<<j);
   using(wr=new StreamWriter(args[2])){
    for(first=start;first<finish && !stop;first++){
      Array.Clear(A,0,512);parentA=bank[first];for(int t=0;t<parentA.Length;t++)A[parentA[t]]=t==0 || t==parentA.Length-1?1:2;
      for(second=first;second<bank.Length && !stop;second++)for(perm=0;perm<maps.Length && !stop;perm++){
        pairs++;Array.Clear(B,0,512);parentB=bank[second];nCommon=0;
        for(int t=0;t<parentB.Length;t++){int x=maps[perm][parentB[t]];B[x]=t==0 || t==parentB.Length-1?1:2;if(A[x]>0)nCommon++;}
        if(nCommon<minCommon)continue;nontrivial++;Build();csums+=count;ceiling=Math.Max(ceiling,parentA.Length-1+gainMax[0]);if(parentA.Length-1+gainMax[0]>=floor)over++;
        int baseEnds=common.Count(v=>!touchRow[v] && A[v]==1);
        calls=0;timed=false;Search(0,parentA.Length,baseEnds);visited+=calls;if(timed)caps++;
      }
    }
    wr.WriteLine("TOTAL "+pairs+" "+nontrivial+" "+caps+" "+visited+" "+csums+" "+leaves+" "+rawPaths+" "+ceiling+" "+over+" "+best);
   }
 }
}
