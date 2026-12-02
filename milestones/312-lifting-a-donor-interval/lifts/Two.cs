using System;
using System.Collections.Generic;

partial class Lifts {
    static readonly int[] sideA=new int[32],sideB=new int[32];
    static int pairs;static int[] walk;static bool canCover,found;
    static void Edge(int a,int b){sideA[pairs]=a;sideB[pairs++]=b;}
    static void StartCase(){pairs=0;walk=null;canCover=false;found=false;}
    static void TwoRegular(int count){
        StartCase();if(hi==lo+1)Edge(lo,hi+2);
        if(hi-lo+1<=n-hi+lo+1){
            for(int k=lo;k<=hi;k++)foreach(int h in related[k])
                if((h<=lo||h>=hi)&&h!=k)Edge(k+1,h<=lo?h:h+2);
        }else{
            for(int h=0;h<=lo;h++)foreach(int k in related[h])
                if(k>=lo&&k<=hi&&h!=k)Edge(k+1,h);
            for(int h=hi;h<n;h++)foreach(int k in related[h])
                if(k>=lo&&k<=hi&&h!=k)Edge(k+1,h+2);
        }
        if(pairs!=count+(hi==lo+1?1:0))throw new InvalidOperationException("Defect count mismatch");
        Decide();
    }
    static void TwoCollapsed(){
        StartCase();Edge(lo,lo+2);
        if(lo>0)Edge(lo-1,lo+2);if(lo+1<n)Edge(lo,lo+3);
        foreach(int h in related[lo])if(h!=lo)Edge(lo+1,h<lo?h:h+2);
        Decide();
    }
    static bool Remains(int j,int s){return sideA[j]!=s&&sideB[j]!=s;}
    static void Decide(){
        if(pairs==0){empty++;Write(Make(),-1);return;}
        First(sideA[0]);if(!found)First(sideB[0]);
        if(canCover)stars++;
    }
    static void First(int s){
        int j=0;while(j<pairs&&!Remains(j,s))j++;
        if(j==pairs){canCover=true;SingleCentre(s);return;}
        Second(s,sideA[j]);if(!found)Second(s,sideB[j]);
    }
    static void Second(int s,int t){
        for(int j=0;j<pairs;j++)if(Remains(j,s)&&Remains(j,t))return;
        canCover=true;Attempt(s,t);
    }
    static IEnumerable<int> Alternatives(int s){
        int last=walk.Length-1;
        if(s>0&&s<last){
            if(walk[s-1]!=walk[s+1])yield return walk[s-1]^walk[s]^walk[s+1];
        }else{
            int neighbour=walk[s==0?1:last-1];
            for(int a=0;a<dim;a++){int v=neighbour^(1<<a);if(v!=walk[s])yield return v;}
        }
    }
    // When s already covers every defect, a distant second edit must remove
    // every defect introduced by the chosen replacement at s.
    static void SingleCentre(int s){
        if(walk==null)walk=Make();
        foreach(int v in Alternatives(s)){
            int other=-1;
            for(int j=0;j<walk.Length;j++)if(Math.Abs(j-s)>1&&Dist(v^walk[j])<=1){
                if(other>=0){other=-2;break;}other=j;
            }
            if(other==-1){int old=walk[s];walk[s]=v;Write(walk,s);walk[s]=old;found=true;return;}
            if(other>=0){Attempt(s,other);if(found)return;}
        }
        if(s>0)Attempt(s-1,s);
        if(!found&&s+1<walk.Length)Attempt(s,s+1);
    }
    static bool Fits(int v,int s,int t){
        if(v==walk[s])return false;
        for(int j=0;j<walk.Length;j++)if(j!=s&&j!=t){
            int d=Dist(v^walk[j]);if(Math.Abs(j-s)==1?d!=1:d<=1)return false;
        }
        return true;
    }
    static void Accept(int s,int t,int v,int w){
        int x=walk[s],y=walk[t];walk[s]=v;walk[t]=w;Write(walk,s,t);
        walk[s]=x;walk[t]=y;found=true;
    }
    static void Attempt(int s,int t){
        centres++;if(walk==null)walk=Make();
        if(s>t){int tmp=s;s=t;t=tmp;}
        if(s+1!=t){
            foreach(int v in Alternatives(s))if(Fits(v,s,t))
                foreach(int w in Alternatives(t))if(Dist(v^w)>1&&Fits(w,t,s)){Accept(s,t,v,w);return;}
            return;
        }
        if(s>0&&t+1<walk.Length){
            int anchor=walk[s-1],delta=anchor^walk[t+1];
            if(Dist(delta)!=3)return;
            for(int a=1;a<(1<<dim);a<<=1)if((delta&a)!=0){
                int v=anchor^a;if(!Fits(v,s,t))continue;
                for(int b=1;b<(1<<dim);b<<=1)if(b!=a&&(delta&b)!=0){
                    int w=v^b;if(Fits(w,t,s)){Accept(s,t,v,w);return;}
                }
            }
            return;
        }
        // An adjacent pair at a free tip has just one fixed outer neighbour.
        bool flip=s==0;
        int first=flip?t:s,next=flip?s:t;
        int fixedSite=walk[flip?t+1:s-1];
        for(int a=0;a<dim;a++){
            int v=fixedSite^(1<<a);if(!Fits(v,first,next))continue;
            for(int b=0;b<dim;b++){
                int w=v^(1<<b);if(Fits(w,next,first)){Accept(first,next,v,w);return;}
            }
        }
    }
}
