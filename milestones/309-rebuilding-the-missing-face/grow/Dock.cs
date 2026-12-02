using System;
using System.Linq;
using System.IO;
using System.Collections.Generic;

class Dock {
 static int[] donor,anchor,steps,map=new int[9],path=new int[514],touch=new int[512];static bool[] taken=new bool[512];
 static int retained,jump,start,end,cut,tipIndex,source,orientation,seed,mask,best,cap;
 static long nodes,glues,charts,capped,exactPlacements;
 static bool overflow,done;
 static StreamWriter wr;
 static int Axis(int step){int a=0;while((step>>a)!=1)a++;return a;}
 static void Put(int v,bool on){taken[v]=on;for(int k=0;k<9;k++)touch[v^(1<<k)]+=on?1:-1;}
 static bool Legal(int z){return !taken[z] && touch[z]==1;}
 static void Save(int last){
   exactPlacements++;
   int left=cut-retained;
   while(left>0 && Legal(donor[left-1])){--left;Put(donor[left],true);}
   int edges=cut-left+last;
   if(edges>best || (edges>=best-2 && edges>=155 && glues<320)){
     ++glues;best=Math.Max(best,edges);
     int[] axes=(int[])map.Clone();int used=mask;
     for(int a=0;a<9;a++)if(axes[a]<0){int u=0;while((used&(1<<u))!=0)u++;axes[a]=u;used|=1<<u;}
     var q=new List<int>();
     for(int i=left;i<=cut;i++)q.Add(donor[i]);
     for(int i=1;i<=last;i++)q.Add(path[i]);
     int root=path[tipIndex];
     for(int i=0;i<q.Count;i++){
       int v=q[i]^root,x=anchor[0];
       for(int a=0;a<9;a++)x^=((v>>axes[a])&1)<<a;
       q[i]=x;
     }
     wr.WriteLine(source+" "+orientation+" "+seed+" "+cut+" "+left+" "+tipIndex+" "+String.Join(",",q));
     if(edges>=192)done=true;
   }
   while(left<cut-retained){Put(donor[left],false);++left;}
 }
 static void Fit(int k,int pos){
   if(done || overflow)return;
   if(++nodes>cap){overflow=true;return;}
   if(k==steps.Length){Save(pos);return;}
   int a=steps[k],known=map[a],v=path[pos];
   if(known>=0){
      int z=v^(1<<known);if(!Legal(z))return;
      path[pos+1]=z;Put(z,true);Fit(k+1,pos+1);Put(z,false);return;
   }
   for(int h=0;h<9 && !overflow && !done;h++){
      if((mask&(1<<h))!=0)continue;
      int z=v^(1<<h);if(!Legal(z))continue;
      mask|=1<<h;map[a]=h;path[pos+1]=z;Put(z,true);Fit(k+1,pos+1);Put(z,false);map[a]=-1;mask^=1<<h;
   }
 }
 static void Connector(int pos){
   tipIndex=pos;Fit(0,pos);
   if(pos==jump || overflow || done)return;
   for(int a=0;a<9 && !overflow && !done;a++){int z=path[pos]^(1<<a);if(!Legal(z))continue;
     path[pos+1]=z;Put(z,true);Connector(pos+1);Put(z,false);}
 }
 public static void Main(string[] args){
   var records=File.ReadAllLines(args[0]).Select(x=>Array.ConvertAll(x.Split(','),int.Parse)).ToArray();
   var seeds=File.ReadAllLines(args[1]).Select(x=>Array.ConvertAll(x.Split(','),int.Parse)).ToArray();
   retained=int.Parse(args[3]);jump=int.Parse(args[4]);start=int.Parse(args[5]);end=Math.Min(int.Parse(args[6]),records.Length);cap=int.Parse(args[7]);
   using(wr=new StreamWriter(args[2])){
     for(source=start;source<end && !done;source++)for(orientation=0;orientation<2 && !done;orientation++){
        donor=(int[])records[source].Clone();if(orientation==1)Array.Reverse(donor);
        for(cut=retained;cut<donor.Length && !done;cut++){
          for(int i=cut-retained;i<=cut;i++)Put(donor[i],true);
          path[0]=donor[cut];
          for(seed=0;seed<seeds.Length && !done;seed++){
            anchor=seeds[seed];steps=new int[anchor.Length-1];for(int j=0;j<steps.Length;j++)steps[j]=Axis(anchor[j]^anchor[j+1]);
            for(int j=0;j<9;j++)map[j]=-1;
            mask=0;nodes=0;overflow=false;charts++;Connector(0);if(overflow)capped++;
          }
          for(int i=cut-retained;i<=cut;i++)Put(donor[i],false);
        }
     }
     wr.WriteLine("TOTAL "+charts+" "+capped+" "+exactPlacements+" "+best);
   }
 }
}
