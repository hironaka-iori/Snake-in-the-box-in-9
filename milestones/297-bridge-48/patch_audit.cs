using System;
using System.Collections.Generic;
using System.IO;

// Independently replay the selected-then-absent preorder search certificate.
class PatchAudit
{
    static int d,n,target,faceMask,faceValue,cursor;
    static int[][] side;
    static int[] colour;
    static short[] tree;
    static int[] component,order,available,required;
    static bool[] seen;
    static byte[] obligations;
    static long replayed,early;

    static int Root(int v) {
        while(component[v]!=v){component[v]=component[component[v]];v=component[v];}
        return v;
    }
    // 0 is undecided, 1 is selected, 2 is absent. Obligations can store both bits.
    static int Close(byte[] state) {
        while(true){
            Array.Clear(available,0,n);Array.Clear(required,0,n);Array.Clear(obligations,0,n);
            int count=0,even=0,first=-1,undecided=0,ends=0,joins=0;
            for(int v=0;v<n;v++){
                component[v]=v;
                if(state[v]==2)continue;
                count++;even+=colour[v]==0?1:0;
                if(state[v]==1)first=v;else undecided++;
                foreach(int w in side[v]){
                    if(state[w]!=2)available[v]++;
                    if(state[w]==1)required[v]++;
                }
            }
            if(Math.Min(count,2*Math.Min(even,count-even)+1)<target+1)return -1;
            for(int v=0;v<n;v++)if(state[v]==1){
                if(available[v]==0 || required[v]>2)return -1;
                if(available[v]==1)ends++;
                foreach(int w in side[v])if(w>v && state[w]==1){
                    int a=Root(v),b=Root(w);
                    if(a==b)return -1;
                    component[a]=b;joins++;
                }
            }
            if(ends>2)return -1;
            int mandatory=count-undecided;
            if(mandatory>=target+1 && joins==mandatory-1)return 1;
            for(int v=0;v<n;v++){
                if(state[v]==2)continue;
                if(state[v]==1){
                    bool mustTake=available[v]==1 || (ends==2 && available[v]==2);
                    foreach(int w in side[v]){
                        if(mustTake && state[w]!=2)obligations[w]|=1;
                        if(required[v]==2 && state[w]!=1)obligations[w]|=2;
                    }
                }else{
                    if(available[v]==0 || required[v]>2 || (ends==2 && available[v]<2))
                        obligations[v]|=2;
                    if(required[v]==2){
                        int rep=-1;
                        foreach(int w in side[v])if(state[w]==1){
                            int r=Root(w);if(rep==r)obligations[v]|=2;rep=r;
                        }
                    }
                }
            }
            // Any completion is connected and contains every prescribed vertex.
            if(first>=0){
                int stop=0;
                order[stop++]=first;
                Array.Clear(seen,0,n);seen[first]=true;
                for(int i=0;i<stop;i++)foreach(int w in side[order[i]]){
                    if(!seen[w] && state[w]!=2){seen[w]=true;order[stop++]=w;}
                }
                for(int v=0;v<n;v++)if(!seen[v] && state[v]!=2)obligations[v]|=2;
            }
            bool changed=false;
            for(int v=0;v<n;v++){
                int combined=state[v]|obligations[v];
                if(combined==3)return -1;
                if(combined!=state[v]){state[v]=(byte)combined;changed=true;}
            }
            if(!changed)return undecided==0?1:0;
        }
    }

    // Even under an already proved contradiction, consume the recorded subtree
    // and require a well-formed preorder with valid labelled split vertices.
    static void Node(byte[] state,int depth) {
        if(cursor>=tree.Length)throw new InvalidDataException("Incomplete preorder");
        int v=tree[cursor++];
        if(v < -1 || v>=n || (v>=0 && (v&faceMask)!=faceValue))
            throw new InvalidDataException("Invalid branch label");
        if(depth>n+1)throw new InvalidDataException("Excessive depth");
        int status=state==null?-1:Close(state);
        if(state!=null)replayed++;
        if(status==1)throw new InvalidDataException("Feasible complete assignment in an exclusion");
        if(v==-1){
            if(status!=-1)throw new InvalidDataException("Unjustified pruning at node "+cursor);
            return;
        }
        if(status==-1){early++;Node(null,depth+1);Node(null,depth+1);return;}
        for(byte value=1;value<=2;value++){
            if(state[v]!=0 && state[v]!=value){Node(null,depth+1);continue;}
            var child=(byte[])state.Clone();child[v]=value;Node(child,depth+1);
        }
    }

    static void Setup(int dimension) {
        d=dimension;n=1<<d;
        side=new int[n][];colour=new int[n];component=new int[n];order=new int[n];
        available=new int[n];required=new int[n];obligations=new byte[n];seen=new bool[n];
        for(int i=0;i<n;i++){
            side[i]=new int[d];
            for(int k=0;k<d;k++)side[i][k]=i^(1<<k);
            if(i!=0)colour[i]=colour[i>>1]^(i&1);
        }
    }
    static void Main(string[] args) {
        var bank=new List<int[]>();
        foreach(string line in File.ReadLines(args[0]))
            bank.Add(Array.ConvertAll(line.Split(' '),int.Parse));
        int cases=0;long total=0;
        foreach(string line in File.ReadLines(args[1])){
            string[] c=line.Split(' ');
            int donor=int.Parse(c[0]),dim=int.Parse(c[1]);
            if(dim!=d)Setup(dim);
            faceMask=int.Parse(c[2]);faceValue=int.Parse(c[3]);target=int.Parse(c[4]);
            byte[] raw=Convert.FromBase64String(c[5]);if(raw.Length%2!=0)throw new InvalidDataException();
            tree=new short[raw.Length/2];
            for(int i=0;i<tree.Length;i++)tree[i]=unchecked((short)(raw[2*i]+256*raw[2*i+1]));
            byte[] state=new byte[n];
            for(int v=0;v<n;v++)if((v&faceMask)!=faceValue)state[v]=2;
            foreach(int v in bank[donor])if((v&faceMask)!=faceValue)state[v]=1;
            cursor=0;
            try {Node(state,0);}
            catch(Exception ex){throw new InvalidDataException("Case "+c[6]+": "+ex.Message,ex);}
            if(cursor!=tree.Length)throw new InvalidDataException("Extra preorder nodes in "+c[6]);
            total+=cursor;cases++;
        }
        Console.WriteLine(cases+" "+total+" "+replayed+" "+early);
    }
}
