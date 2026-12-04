using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

class Unrotate {
    static int n, id, l, r, oldDiff, newDiff, max, free;
    static int[] q, axis, image, map, first, last;
    static int[] representatives, successfulCuts, distinctModes;
    static long[] nodes, leaves;
    static Dictionary<string,int> shape;
    static StreamWriter output;
    static string Key(int[] seq,bool reverse) {
        int[] assigned=new int[n];int next=1;
        char[] letters=new char[seq.Length-1];
        for(int k=0;k<letters.Length;k++) {
            int j=reverse?seq.Length-2-k:k,bit=Array.IndexOf(axis,seq[j]^seq[j+1]);
            if(assigned[bit]==0)assigned[bit]=next++;
            letters[k]=(char)(64+assigned[bit]);
        }return new String(letters);
    }
    static void Save(int mode) {
        var path=new List<int>();
        path.AddRange(q.Take(l));
        path.AddRange(image.Skip(l+1).Take(r-l-1));
        path.AddRange(q.Skip(r+1));
        var seq=path.ToArray();
        if(seq.Length!=q.Length-2)throw new Exception("Length");
        string a=Key(seq,false),b=Key(seq,true),key=String.CompareOrdinal(a,b)<0?a:b;
        int done;shape.TryGetValue(key,out done);
        if((done&(1<<mode))!=0)return;
        shape[key]=done|1<<mode;distinctModes[mode]++;
        output.WriteLine("W "+id+" "+mode+" "+l+" "+r+" "+String.Join(",",map)+" "+String.Join(",",seq));
    }
    static void Assign(int j,int current,int used,int mode) {
        nodes[mode]++;
        if(j==r-1) {
            if(current!=q[r])throw new Exception("Endpoint");
            leaves[mode]++;Save(mode);return;
        }
        int dir=Array.IndexOf(axis,q[j]^q[j+1]);int bound=map[dir];
        bool usedFree=false;
        for(int b=0;b<n;b++) {
            int bit=axis[b];
            if(bound>=0 && b!=bound)continue;
            if(bound<0) {
                if((used&bit)!=0 || ((oldDiff>>dir^newDiff>>b)&1)!=0)continue;
                if((free&bit)!=0) {if(usedFree)continue;usedFree=true;}
            }
            int v=current^bit;
            if(j+1<r-1 && (first[v]<l || last[v]>r))continue;
            if(bound<0)map[dir]=b;image[j+1]=v;
            Assign(j+1,v,used|bit,mode);
            if(bound<0)map[dir]=-1;
        }
    }
    static int Pop(int mask) {int count=0;while(mask!=0){count++;mask&=mask-1;}return count;}
    static void Find(){
        int[] prefix=new int[q.Length],suffix=new int[q.Length],at=Enumerable.Repeat(-1,max).ToArray();
        first=new int[max];last=new int[max];image=new int[q.Length];map=new int[n];
        for(int j=0;j<q.Length;j++){at[q[j]]=j;if(j>0)prefix[j]=prefix[j-1]|(q[j]^q[j-1]);}
        for(int j=q.Length-2;j>=0;j--)suffix[j]=suffix[j+1]|(q[j]^q[j+1]);
        for(int x=0;x<max;x++){
            first[x]=at[x]<0?q.Length:at[x];last[x]=at[x];
            foreach(int bit in axis){int j=at[x^bit];if(j>=0){first[x]=Math.Min(first[x],j);last[x]=Math.Max(last[x],j);}}
        }
        for(l=0;l+4<q.Length;l++)for(r=l+4;r<q.Length;r++){
            oldDiff=q[l+1]^q[r-1];newDiff=q[l]^q[r];if(Pop(oldDiff)!=Pop(newDiff))continue;
            int mode=(q[l]^q[l+1])==(q[r-1]^q[r])?0:1;
            free=(max-1)&~(prefix[l]|suffix[r]);representatives[mode]++;long before=leaves[mode];
            for(int j=0;j<n;j++)map[j]=-1;
            image[l+1]=q[l];Assign(l+1,q[l],0,mode);
            if(leaves[mode]>before)successfulCuts[mode]++;
        }
    }
    static void Main(string[] args) {
        n=int.Parse(args[2]);max=1<<n;axis=Enumerable.Range(0,n).Select(a=>1<<a).ToArray();
        using(output=new StreamWriter(args[1]))foreach(string line in File.ReadLines(args[0])){
            q=Array.ConvertAll(line.Split(','),int.Parse);shape=new Dictionary<string,int>();
            representatives=new int[2];successfulCuts=new int[2];distinctModes=new int[2];nodes=new long[2];leaves=new long[2];
            Find();
            output.WriteLine("S "+id+" "+String.Join(",",representatives)+" "+String.Join(",",successfulCuts)+" "+
                String.Join(",",nodes)+" "+String.Join(",",leaves)+" "+String.Join(",",distinctModes)+" "+shape.Count);
            output.Flush();id++;
        }
    }
}
