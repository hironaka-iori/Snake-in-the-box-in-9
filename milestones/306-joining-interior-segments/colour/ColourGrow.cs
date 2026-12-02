using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

partial class Colour {
    static int target,loCore,hiCore,coreEdges,originalOffset;
    static readonly int[] path=new int[520],contacts=new int[512];
    static readonly bool[] taken=new bool[512];
    static long colourings,tailNodes,chartCount,chartFresh,cacheDrops;
    static HashSet<string> charts=new HashSet<string>(),coreShapes=new HashSet<string>(),highShapes=new HashSet<string>();
    static HashSet<string> archive;
    static long[] knownLengths=new long[3],newLengths=new long[3];
    static string Canon(int[] seq,int len,bool reversed,bool projected){
        int[] ids=new int[512];int next=1;var word=new char[len];
        for(int i=0;i<len;i++){
            int j=reversed?len-1-i:i;
            int s=seq[j]^seq[j+1];
            if(s==0 && projected)word[i]='*';
            else {if(ids[s]==0)ids[s]=next++;word[i]=(char)('0'+ids[s]-1);}
        }
        return new String(word);
    }
    static string Shape(int[] seq,int len,bool projected){
        string f=Canon(seq,len,false,projected),r=Canon(seq,len,true,projected);
        return String.CompareOrdinal(f,r)<=0?f:r;
    }
    static void Put(int x,bool on){
        taken[x]=on;for(int a=0;a<n;a++)contacts[x^(1<<a)]+=on?1:-1;
    }
    static void Right(int lo,int hi){
        ++tailNodes;int len=hi-lo;
        if(len>=target-2){
            int[] q=new int[len+1];Array.Copy(path,lo,q,0,q.Length);
            string key=Shape(q,len,false);
            if(highShapes.Add(key)){
                bool found=archive.Contains(key);
                (found?knownLengths:newLengths)[len-(target-2)]++;
                if(!found || knownLengths[len-(target-2)]==1)
                    output.WriteLine("PATH "+source+" "+axes+" "+originalOffset+" "+(loCore-lo)+" "+(hi-hiCore)+" "+String.Join(",",q));
            }
            if(len>=target){stop=true;return;}
        }
        int tip=path[hi];
        for(int a=0;a<n && !stop;a++){
            int z=tip^(1<<a);if(taken[z] || contacts[z]!=1)continue;
            path[hi+1]=z;Put(z,true);Right(lo,hi+1);Put(z,false);
        }
    }
    static void Left(int lo,int hi){
        ++tailNodes;Right(lo,hi);if(stop || hi-lo>=target)return;
        int tip=path[lo];
        for(int a=0;a<n && !stop;a++){
            int z=tip^(1<<a);if(taken[z] || contacts[z]!=1)continue;
            path[lo-1]=z;Put(z,true);Left(lo-1,hi);Put(z,false);
        }
    }
    static bool Regrow(){
        ++colourings;int[] even={0,3,5,6};int[] q=new int[count];
        for(int i=0;i<count;i++)q[i]=Inflate(baseSite[i],even[col[positionClass[i]]]^(side[i]*7));
        string key=Shape(q,count-1,false);
        if(coreShapes.Count>=35000){coreShapes.Clear();++cacheDrops;}
        if(!coreShapes.Add(key))return false;
        loCore=target-coreEdges;hiCore=loCore+coreEdges;
        Array.Copy(q,0,path,loCore,count);foreach(int v in q)Put(v,true);
        Left(loCore,hiCore);foreach(int v in q)Put(v,false);
        return stop;
    }
    public static void GrowMain(string[] args){
        n=int.Parse(args[1]);baseDim=n-3;size=1<<baseDim;limit=int.Parse(args[2]);
        coreEdges=int.Parse(args[3]);target=int.Parse(args[4]);
        int first=int.Parse(args[5]),last=int.Parse(args[6]),jump=int.Parse(args[7]);
        var donors=File.ReadAllLines(args[0]);archive=new HashSet<string>(File.ReadAllLines(args[8]));
        for(int i=1;i<pop.Length;i++)pop[i]=pop[i>>1]+(i&1);
        count=coreEdges+1;
        using(output=new StreamWriter(args[9])){
            for(source=first;source<last && !stop;source++){
                bankPath=Array.ConvertAll(donors[source].Split(','),int.Parse);
                for(axes=1;axes<(1<<n) && !stop;axes++)if(pop[axes]==3){
                    var trace=new int[bankPath.Length];
                    for(int i=0;i<trace.Length;i++){
                        int h=0;for(int a=0;a<n;a++)if((axes&(1<<a))==0)trace[i]|=((bankPath[i]>>a)&1)<<h++;
                    }
                    for(originalOffset=0;originalOffset+coreEdges<trace.Length && !stop;originalOffset+=jump){
                        ++chartCount;Array.Copy(trace,originalOffset,baseSite,0,count);
                        if(charts.Count>=35000){charts.Clear();++cacheDrops;}
                        if(!charts.Add(Shape(baseSite,coreEdges,true)))continue;
                        ++chartFresh;if(!Build())throw new Exception("Invalid donor projection");
                        exhausted=false;calls=0;Paint(0,0);nodes+=calls;if(exhausted)unknown++;
                    }
                }
                output.WriteLine("ROW "+source+" "+chartCount+" "+chartFresh+" "+colourings+" "+nodes+" "+tailNodes+" "+unknown+" "+cacheDrops+" "+String.Join(",",knownLengths)+" "+String.Join(",",newLengths));output.Flush();
            }
        }
    }
}
class GrowEntry { public static void Main(string[] args){Colour.GrowMain(args);} }
