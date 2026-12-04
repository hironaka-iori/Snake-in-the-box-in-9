using System;
using System.IO;
using System.Linq;
using System.IO.Compression;
using System.Collections.Generic;

class Boundary {
    static int n,space,floor,goal,limit,sourceId;
    static bool saturated,record;
    static HashSet<string> store=new HashSet<string>();
    static List<string> paths=new List<string>();
    static StreamWriter output;
    static long pivots,extensions,trims,states;
    static int[] earliestContact,ball,labels,indexOf;
    static char[] fwd,rev;
    static int[][] swap;
    static void Normal(int[] p,int count,bool reverse,char[] dst){
        for(int b=0;b<n;b++)labels[b]=-1;int next=0;
        for(int i=0;i<count-1;i++){int j=reverse?count-2-i:i;
            int b=indexOf[p[j]^p[j+1]];if(labels[b]<0)labels[b]=next++;
            dst[i]=(char)('a'+labels[b]);
        }
    }
    // Four axis labels fit in each 16-bit character. The length distinguishes padded final groups.
    static string Pack(char[] word,int length){
        char[] data=new char[1+(length+3)/4];data[0]=(char)length;
        for(int i=0;i<length;i++)data[1+i/4]|=(char)((word[i]-'a')<<(4*(i%4)));
        return new string(data);
    }
    static int[] Vertices(string key){
        int[] p=new int[key[0]+1];
        for(int i=0;i<key[0];i++)p[i+1]=p[i]^(1<<((key[1+i/4]>>(4*(i%4)))&15));
        return p;
    }
    static void Add(int[] p,int count,string how){
        if(record||saturated)return;
        Normal(p,count,false,fwd);Normal(p,count,true,rev);bool smaller=false;
        for(int i=0;i<count-1;i++)if(fwd[i]!=rev[i]){smaller=rev[i]<fwd[i];break;}
        char[] order=smaller?rev:fwd;string key=Pack(order,count-1);if(store.Contains(key))return;
        if(paths.Count>=limit){saturated=true;return;}
        store.Add(key);paths.Add(key);output.WriteLine(sourceId+" "+how+" "+new string(order,0,count-1));
        if(count-1>=goal){output.Flush();record=true;}
    }
    static void Visit(string key){
        int[] p=Vertices(key);int m=p.Length-1;int[] q=new int[m+2];
        Array.Clear(ball,0,space);
        for(int v=0;v<space;v++)earliestContact[v]=m+1;
        for(int i=m;i>=0;i--){int v=p[i];earliestContact[v]=i;ball[v]++;
            for(int j=0;j<n;j++){int u=v^(1<<j);ball[u]++;earliestContact[u]=i;}}
        for(int k=0;k<2;k++){
            int tip=k==0?p[0]:p[m];
            Array.Copy(p,0,q,k==0?1:0,m+1);
            for(int b=0;b<n;b++){int v=tip^(1<<b);if(ball[v]!=1)continue;
                q[k==0?0:m+1]=v;extensions++;Add(q,m+2,"e"+k+","+b);}
            if(m>floor){Array.Copy(p,k==0?1:0,q,0,m);trims++;Add(q,m,"t"+k);}
        }
        int[] ranges=new int[m+2];
        for(int h=0;h<swap.Length;h++){
            int[] map=swap[h];if(map==null)continue;
            int first=m,last=-1;
            for(int j=0;j<m;j++)if(((p[j]^p[j+1])&h)!=0){first=Math.Min(first,j);last=j;}
            for(int phase=0;phase<2;phase++){
                int t=phase*h;Array.Clear(ranges,0,m+2);
                for(int j=1;j<=m;j++){
                    int earliest=earliestContact[map[p[j]]^t];
                    if(earliest+2<=j){ranges[earliest]++;ranges[j]--;}
                }
                int blocked=0;
                for(int cut=0;cut<m;cut++){
                    blocked+=ranges[cut];
                    if(cut<=first||cut>last||blocked!=0||(map[p[cut]]^t)!=p[cut])continue;
                    pivots++;Array.Copy(p,0,q,0,cut+1);
                    for(int i=cut+1;i<=m;i++)q[i]=map[p[i]]^t;
                    Add(q,m+1,"p"+cut+","+h);
                }
            }
        }
    }
    public static void Main(string[] args){
        n=int.Parse(args[2]);space=1<<n;floor=int.Parse(args[3]);goal=int.Parse(args[4]);limit=int.Parse(args[5]);
        labels=new int[n];earliestContact=new int[space];ball=new int[space];indexOf=new int[space];
        fwd=new char[space];rev=new char[space];swap=new int[space][];
        for(int a=0;a<n;a++){indexOf[1<<a]=a;
            for(int b=a+1;b<n;b++){int t=(1<<a)|(1<<b);swap[t]=new int[space];
                for(int x=0;x<space;x++)swap[t][x]=(((x>>a)^(x>>b))&1)!=0?x^t:x;}}
        // Copy the already closed higher-floor component, preserving all parent IDs.
        // Only boundary vertices can have new legal neighbours after lowering the floor by one.
        using(var packedOut=new GZipStream(File.Create(args[1]),CompressionLevel.Fastest))
        using(output=new StreamWriter(packedOut)){
            using(var input=new StreamReader(new GZipStream(File.OpenRead(args[0]),CompressionMode.Decompress))){
                string line;
                while((line=input.ReadLine())!=null){
                    string word=line.Substring(line.LastIndexOf(' ')+1);string code=Pack(word.ToCharArray(),word.Length);
                    if(!store.Add(code))throw new InvalidDataException("Duplicate starting ledger entry.");
                    paths.Add(code);output.WriteLine(line);
                }
            }
            int inherited=paths.Count;
            int resumeAt=int.Parse(args[6]);
            for(sourceId=0;resumeAt<0&&sourceId<inherited&&!saturated;sourceId++)if(paths[sourceId][0]==floor+1){
                int[] p=Vertices(paths[sourceId]);int[] q=new int[p.Length-1];trims+=2;
                Array.Copy(p,1,q,0,q.Length);Add(q,q.Length,"t0");
                Array.Copy(p,0,q,0,q.Length);Add(q,q.Length,"t1");
            }
            for(sourceId=resumeAt<0?inherited:resumeAt;sourceId<paths.Count&&!saturated&&!record;sourceId++){Visit(paths[sourceId]);states++;}
            Console.WriteLine(paths.Count+" "+inherited+" "+states+" "+pivots+" "+extensions+" "+trims+" "+saturated+" "+record);
        }
    }
}
