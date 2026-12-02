using System;
using System.Linq;
using System.IO;
using System.Collections.Generic;

partial class GrowRare {
 class BothState {public int l,r,free,score,side,added;public ulong[] blocked;public BothState prev;}
 static int[] Balanced(int[] q,int width,int jitter){
    var used=new ulong[8];for(int i=1;i<q.Length-1;i++)for(int k=0;k<8;k++)used[k]|=ball[q[i],k];
    var root=new BothState{l=q[0],r=q[q.Length-1],blocked=used,free=512-used.Sum(x=>Pop(x))};
    var front=new List<BothState>{root};var latest=root;
    int stride=1+rnd.Next(12),phase=rnd.Next(2*stride),weight=2+rnd.Next(9);
    for(int depth=0;depth<193-q.Length;depth++){
      var next=new List<BothState>();int pref=((depth+phase)/stride)%2;
      foreach(var s in front){
        for(int turn=0;turn<2;turn++){
          int side=turn^pref,t=side==0?s.l:s.r,opp=side==0?s.r:s.l,children=0;
          ulong[] blocked=null;int free=s.free;
          for(int a=0;a<9;a++){
            int z=nei[t,a];ulong bit=1UL<<(z&63);
            if(((s.blocked[z>>6]|ball[opp,z>>6])&bit)!=0)continue;
            if(blocked==null){
              blocked=new ulong[8];for(int k=0;k<8;k++){blocked[k]=s.blocked[k]|ball[t,k];free-=Pop(blocked[k]^s.blocked[k]);}
            }
            int d=0,od=0;
            for(int b=0;b<9;b++){
              int x=nei[z,b],y=nei[opp,b];
              if(((blocked[x>>6]|ball[opp,x>>6])&(1UL<<(x&63)))==0)d++;
              if(((blocked[y>>6]|ball[z,y>>6])&(1UL<<(y&63)))==0)od++;
            }
            int score=weight*free+3*Math.Min(3,d)+3*Math.Min(3,od)+rnd.Next(jitter);
            next.Add(new BothState{l=side==0?z:opp,r=side==0?opp:z,free=free,blocked=blocked,
               score=score,side=side,added=z,prev=s});children++;
          }
          if(children!=0)break;
        }
      }
      if(next.Count==0)break;next.Sort((a,b)=>b.score.CompareTo(a.score));
      if(next.Count>width)next.RemoveRange(width,next.Count-width);front=next;latest=next[0];
    }
    var left=new List<int>();var right=new List<int>();
    while(latest.prev!=null){(latest.side==0?left:right).Add(latest.added);latest=latest.prev;}
    right.Reverse();return left.Concat(q).Concat(right).ToArray();
 }
 static readonly int[] bfs=new int[512],pred=new int[512],tag=new int[512];static int stamp;
 static int[] Finish(int tip,int target){
    ++stamp;tag[tip]=stamp;pred[tip]=-1;bfs[0]=tip;int front=0,tail=1;
    while(front<tail){
      int v=bfs[front++];
      for(int a=0;a<9;a++){
        int z=nei[v,a];if(z==target){var r=new List<int>();for(int i=v;i!=tip;i=pred[i])r.Add(i);r.Reverse();return r.ToArray();}
        if(z<32 || used[z] || tag[z]==stamp)continue;
        int allowed=(Array.IndexOf(neiList[tip],z)>=0?1:0)+(Array.IndexOf(neiList[target],z)>=0?1:0);
        if(touches[z]!=allowed)continue;
        tag[z]=stamp;pred[z]=v;bfs[tail++]=z;
      }
    }
    return null;
 }
 static long connectorHits,connectorTrials;
 static int[] Remodel(int[] q,bool forceBetween){
    int i=0,j=0;
    if(forceBetween){
      var gaps=new List<int>();int last=-1;
      for(int x=0;x<q.Length;x++)if(q[x]<32){if(last>=0 && x>last+1){gaps.Add(last);gaps.Add(x);}last=x;}
      int k=2*rnd.Next(gaps.Count/2);i=gaps[k];j=gaps[k+1];
    }else{
      for(int k=0;k<20;k++){
        i=rnd.Next(q.Length-5);j=Math.Min(q.Length-1,i+3+rnd.Next(26));
        if(!q.Skip(i+1).Take(j-i-1).Any(z=>z<32))break;
        if(k==19)return q;
      }
    }
    Array.Clear(used,0,512);Array.Clear(touches,0,512);
    for(int k=0;k<q.Length;k++)if(k<=i || k>=j)Put(q[k],true);
    int[] bestBridge=null;int threshold=Math.Max(0,j-i-1-rnd.Next(forceBetween?7:4));
    for(int attempt=0;attempt<12;attempt++){
      ++connectorTrials;
      var trail=new List<int>();int current=q[i],target=q[j],steps=rnd.Next(4+2*(j-i));
      for(int k=0;k<steps;k++){
        int chosen=-1,options=0;
        for(int a=0;a<9;a++){int z=nei[current,a];if(z>=32 && !used[z] && touches[z]==1 && Array.IndexOf(neiList[target],z)<0 && rnd.Next(++options)==0)chosen=z;}
        if(chosen<0)break;trail.Add(chosen);Put(chosen,true);current=chosen;
      }
      int[] suffix=Finish(current,target);
      if(suffix!=null && trail.Count+suffix.Length>=threshold){
        int[] bridge=trail.Concat(suffix).ToArray();if(bestBridge==null || bridge.Length>bestBridge.Length)bestBridge=bridge;
      }
      foreach(int z in trail)Put(z,false);
    }
    if(bestBridge==null)return q;
    int[] result=q.Take(i+1).Concat(bestBridge).Concat(q.Skip(j)).ToArray();
    if(!q.SequenceEqual(result))++connectorHits;return result;
 }
 static int[] Shave(int[] q,int cap){
    int first=Array.FindIndex(q,z=>z<32),last=q.Length-1-Array.FindLastIndex(q,z=>z<32);
    int l=rnd.Next(Math.Min(cap,first)+1),r=rnd.Next(Math.Min(cap,last)+1);
    return q.Skip(l).Take(q.Length-l-r).ToArray();
 }
 public static void Main(string[] args){
   for(int x=1;x<256;x++)bytePop[x]=bytePop[x/2]+x%2;
   for(int x=0;x<512;x++){ball[x,x>>6]|=1UL<<(x&63);neiList[x]=new int[9];for(int a=0;a<9;a++){int v=x^(1<<a);nei[x,a]=neiList[x][a]=v;ball[x,v>>6]|=1UL<<(v&63);}}
   var seeds=File.ReadAllLines(args[0]).Select(t=>Array.ConvertAll(t.Split(','),int.Parse)).ToArray();
   int rounds=int.Parse(args[2]),w=int.Parse(args[3]);rnd=new Random(int.Parse(args[4]));
   for(int k=0;k<512;k++){for(int a=0;a<9;a++)moveOrder[k,a]=a;for(int j=8;j>0;j--){int i=rnd.Next(j+1),m=moveOrder[k,j];moveOrder[k,j]=moveOrder[k,i];moveOrder[k,i]=m;}}
   int[] champ=seeds.OrderByDescending(q=>q.Length).First();int best=champ.Length;foreach(var q in seeds)Keep(q,best);
   using(var wr=new StreamWriter(args[1])){
    wr.WriteLine("-1 "+String.Join(",",champ));wr.Flush();
    for(int t=0;t<rounds && best<193;t++){
      int[] q=(int[])(t%17==0?seeds[rnd.Next(seeds.Length)]:t%5==0?champ:pool[rnd.Next(pool.Count)]).Clone();
      if(rnd.Next(2)==0)Array.Reverse(q);
      int mode=rnd.Next(8);
      if(2<=mode && mode<=6)q=Shave(q,mode==6?90:24+rnd.Next(30));
      if(mode<4){q=Remodel(q,mode%2==0);if(mode<2)q=Reroute(q,true);}
      if(mode==4)q=Pivot(q);
      if(mode==7)for(int k=0;k<3;k++)q=Reroute(q,k!=0);
      q=Balanced(q,w,10+rnd.Next(80));
      if(q.Length>best){best=q.Length;champ=q;wr.WriteLine(t+" "+String.Join(",",q));wr.Flush();}
      Keep(q,best);
    }
    wr.WriteLine("STATS connector_trials="+connectorTrials+" changed_connectors="+connectorHits+" bridges="+bridgeHits+" pivots="+pivots+" distinct="+known.Count);
   }
 }
}
