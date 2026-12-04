using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

// An interval receives a cube isometry. Each of its two ports is one edge.
class Rotate {
    static int n, size, id, left, right, targetBit, sourceBit, rightOldBit, rightNewBit, endpointDiff, imageDiff;
    static int[] path, location, transition, weights, first, last, map, image;
    static int[][] touching;
    static int budget, visits;
    static bool capped, solved, stopAtWitness, distinctAxes;
    static long placements, sourceChoices, exteriorChoices, charts, nodes, caps, wins;
    static StreamWriter output;

    static bool InsidePort(int site, int anchor) {
        // Count all closed-neighbourhood contacts in the middle except the intended anchor.
        foreach(int j in touching[site])
            if(j >= left && j <= right && j != anchor) return false;
        return true;
    }

    static void Extend(int j, int current, int used) {
        if(capped || solved) return;
        if(++visits > budget) { capped=true;return; }
        if(j==right) {
            if(current != (path[right]^rightNewBit)) throw new Exception("Endpoint displacement");
            wins++;
            var full=new List<int>();
            full.AddRange(path.Take(left+1));
            full.AddRange(image.Skip(left).Take(right-left+1));
            full.AddRange(path.Skip(right));
            output.WriteLine("W "+id+" "+left+" "+right+" "+sourceBit+" "+targetBit+" "+rightOldBit+" "+rightNewBit+" "+
                             String.Join(",",map)+" "+String.Join(",",full));
            solved=stopAtWitness;
            return;
        }
        int step=transition[j], bound=map[step];
        for(int b=0;b<n && !capped && !solved;b++) {
            int bit=1<<b;
            if(bound>=0 && bound!=b)continue;
            if(bound<0 && ((used & bit)!=0 || ((endpointDiff>>step ^ imageDiff>>b)&1)!=0))continue;
            int site=current^bit;
            if(j+1<right && !(first[site]>left && last[site]<right))continue;
            if(bound<0)map[step]=b;
            image[j+1]=site;
            Extend(j+1,site,used|bit);
            if(bound<0)map[step]=-1;
        }
    }

    static void Search() {
        size=1<<n;
        location=Enumerable.Repeat(-1,size).ToArray();
        transition=new int[path.Length-1]; image=new int[path.Length]; map=new int[n];
        for(int j=0;j<path.Length;j++) {
            location[path[j]]=j;
            if(j+1<path.Length)transition[j]=Array.IndexOf(weights,path[j]^path[j+1]);
        }
        touching=new int[size][];first=new int[size];last=new int[size];
        for(int x=0;x<size;x++) {
            var a=new List<int>();
            if(location[x]>=0)a.Add(location[x]);
            foreach(int bit in weights)if(location[x^bit]>=0)a.Add(location[x^bit]);
            touching[x]=a.ToArray();first[x]=a.Count==0?path.Length:a.Min();last[x]=a.Count==0?-1:a.Max();
        }
        for(left=0;left+2<path.Length && !solved;left++)for(right=left+2;right<path.Length && !solved;right++) {
            placements++;
            endpointDiff=path[left]^path[right];
            var innerLeft=new List<int>(); var innerRight=new List<int>();
            var outerLeft=new List<int>(); var outerRight=new List<int>();
            for(int i=0;i<n;i++) {
                int bit=weights[i],p=path[left]^bit,q=path[right]^bit;
                if(InsidePort(p,left))innerLeft.Add(i);
                if(InsidePort(q,right))innerRight.Add(i);
                if(first[p]==left && last[p]<right)outerLeft.Add(i);
                if(last[q]==right && first[q]>left)outerRight.Add(i);
            }
            foreach(int c in innerLeft)foreach(int e in innerRight) {
                if((c!=e)!=distinctAxes)continue;
                sourceChoices++;
            }
            if(innerLeft.Count==0 || innerRight.Count==0)continue;
            foreach(int a in outerLeft)foreach(int b in outerRight) {
                if((a!=b)!=distinctAxes)continue;
                targetBit=weights[a]; rightNewBit=weights[b];
                imageDiff=endpointDiff^targetBit^rightNewBit;
                // Unequal bit flips preserve weight only when one lies in the old support.
                if(a!=b && ((endpointDiff>>a^endpointDiff>>b)&1)==0)continue;
                exteriorChoices++;
                foreach(int c in innerLeft)foreach(int e in innerRight) {
                    if(solved)break;
                    if((c!=e)!=distinctAxes)continue;
                    if(((endpointDiff>>c^imageDiff>>a)&1)!=0 || ((endpointDiff>>e^imageDiff>>b)&1)!=0)continue;
                    sourceBit=weights[c]; rightOldBit=weights[e];
                    for(int j=0;j<n;j++)map[j]=-1;
                    map[c]=a; map[e]=b;
                    image[left]=path[left]^targetBit;visits=0;capped=false;charts++;
                    Extend(left,image[left],targetBit|rightNewBit);
                    nodes+=visits;if(capped)caps++;
                }
            }
        }
    }
    static void Main(string[] args) {
        n=int.Parse(args[2]);budget=int.Parse(args[3]);stopAtWitness=args[4]=="stop";distinctAxes=args[5]=="different";weights=Enumerable.Range(0,n).Select(a=>1<<a).ToArray();
        using(output=new StreamWriter(args[1]))foreach(string line in File.ReadLines(args[0])) {
            path=Array.ConvertAll(line.Split(','),int.Parse); placements=sourceChoices=exteriorChoices=charts=nodes=caps=wins=0;
            Search();
            output.WriteLine("S "+id+" "+placements+" "+sourceChoices+" "+exteriorChoices+" "+charts+" "+nodes+" "+caps+" "+wins);
            output.Flush();id++;if(solved)break;
        }
    }
}
