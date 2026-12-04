using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

partial class Three {
    static int[] neighboursUsed,lExt,rExt;
    static long endpointStates,endpointWays;
    static int extendedBest=-1;
    static List<int> core;
    static void Mark(int v,int change){
        neighboursUsed[v]+=change;
        for(int axis=0;axis<n;axis++)neighboursUsed[v^(1<<axis)]+=change;
    }
    static void Extend(bool right,int tip,int length,int leftLength){
        if(halt)return;
        endpointStates++;
        if(right){
            endpointWays++;
            int edges=core.Count-1+leftLength+length;
            if(edges>extendedBest){
                extendedBest=edges;
                var path=lExt.Take(leftLength).Reverse().Concat(core).Concat(rExt.Take(length));
                output.WriteLine("X "+id+" "+leftLength+" "+length+" "+string.Join(",",path));output.Flush();
            }
            if(edges>=target){halt=true;return;}
        }else Extend(true,core[core.Count-1],0,length);
        for(int b=0;b<n&&!halt;b++){
            int v=tip^(1<<b);
            if(neighboursUsed[v]!=1)continue;
            // A selected vertex adjacent to the tip has a count of at least two, including itself.
            (right?rExt:lExt)[length]=v;Mark(v,1);Extend(right,v,length+1,leftLength);Mark(v,-1);
        }
    }
    static void BothEnds(List<int> q){
        if(neighboursUsed==null){neighboursUsed=new int[size];lExt=new int[size];rExt=new int[size];}
        Array.Clear(neighboursUsed,0,size);
        foreach(int v in q)Mark(v,1);core=q;Extend(false,q[0],0,0);
    }
}
