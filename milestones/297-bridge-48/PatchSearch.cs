using System;
using System.IO;
using System.Collections.Generic;
using System.Linq;

// Binary choices reconstruct the induced vertex set inside one cube face.
class PatchSearch {
    static int dim, n, goal, limit, nodes;
    static int[] colours, degree, available, component, queue;
    static sbyte[] change;
    static List<short> tree;
    static int[] witness;

    static bool Set(sbyte[] state,int v,sbyte decision) {
        if (state[v]!=0) return state[v]==decision;
        if (change[v]!=0) return change[v]==decision;
        change[v]=decision;
        return true;
    }
    static int Reduce(sbyte[] st) {
        for(;;) {
            Array.Clear(change,0,n);
            int mandatory=0, first=-1, open=0, ends=0, even=0, odd=0;
            for(int v=0;v<n;v++) {
                if(st[v]<0)continue;
                int selected=0, possible=0;
                for(int j=0;j<dim;j++) {
                    int u=v^(1<<j);
                    if(st[u]>=0)possible++;
                    if(st[u]>0)selected++;
                }
                degree[v]=selected;available[v]=possible;
                if(colours[v]==0)even++;else odd++;
                if(st[v]>0) {
                    mandatory++;first=v;
                    if(selected>2 || possible==0)return -1;
                    if(possible==1)ends++;
                } else {
                    open++;
                    if((selected>2 || possible==0) && !Set(st,v,-1))return -1;
                }
            }
            if(ends>2 || Math.Min(even+odd,2*Math.Min(even,odd)+1)<goal)return -1;
            for(int v=0;v<n;v++) if(st[v]>0) {
                bool force=available[v]==1 || (ends==2 && available[v]==2);
                for(int j=0;j<dim;j++) {
                    int u=v^(1<<j);
                    if(st[u]==0 && degree[v]==2 && !Set(st,u,-1))return -1;
                    if(st[u]>=0 && force && !Set(st,u,1))return -1;
                }
            } else if(st[v]==0 && ends==2 && available[v]<2 && !Set(st,v,-1))return -1;

            // Every required component is a path. Its endpoints may not be joined into a cycle.
            Array.Clear(component,0,n);
            int count=0;
            for(int v=0;v<n;v++)if(st[v]==1 && component[v]==0) {
                count++;
                int size=1,sum=0;queue[0]=v;component[v]=count;
                for(int i=0;i<size;i++) {
                    int u=queue[i];sum+=degree[u];
                    for(int j=0;j<dim;j++) {
                        int w=u^(1<<j);
                        if(st[w]==1 && component[w]==0) {component[w]=count;queue[size++]=w;}
                    }
                }
                if(sum==2*size)return -1;
            }
            if(count==1 && mandatory>=goal) {
                int tip=-1;
                for(int v=0;v<n;v++)if(st[v]==1 && degree[v]==1){tip=v;break;}
                if(tip>=0) {
                    witness=new int[mandatory];int prev=-1;
                    for(int i=0;i<mandatory;i++) {
                        witness[i]=tip;int next=-1;
                        for(int j=0;j<dim;j++){int u=tip^(1<<j);if(st[u]==1 && u!=prev){next=u;break;}}
                        prev=tip;tip=next;
                    }
                    return -2;
                }
            }
            if(open==0)return -1;
            for(int v=0;v<n;v++)if(st[v]==0 && degree[v]==2) {
                int tag=0;
                for(int j=0;j<dim;j++){int u=v^(1<<j);if(st[u]==1){if(tag==component[u] && !Set(st,v,-1))return -1;tag=component[u];}}
            }
            // Required vertices must all be connected through still available vertices.
            Array.Clear(component,0,n);int reached=1;queue[0]=first;component[first]=1;
            for(int i=0;i<reached;i++)for(int j=0;j<dim;j++) {
                int u=queue[i]^(1<<j);
                if(st[u]>=0 && component[u]==0) {component[u]=1;queue[reached++]=u;}
            }
            bool any=false;
            for(int v=0;v<n;v++) {
                if(st[v]>=0 && component[v]==0 && !Set(st,v,-1))return -1;
                if(change[v]!=0){st[v]=change[v];any=true;}
            }
            if(any)continue;
            int best=-1,rank=-1;
            for(int v=0;v<n;v++)if(st[v]==0) {
                int s=6*degree[v]+available[v];
                for(int j=0;j<dim;j++) {int u=v^(1<<j);if(st[u]==1 && degree[u]<2)s+=10-available[u];}
                if(s>rank){rank=s;best=v;}
            }
            return best;
        }
    }
    static int Search(sbyte[] st) {
        if(nodes>=limit)return 0;
        nodes++;
        int v=Reduce(st);
        if(v==-2)return 1;
        if(v<0){tree.Add(-1);return -1;}
        tree.Add((short)v);
        var selected=(sbyte[])st.Clone();selected[v]=1;int a=Search(selected);
        if(a>=0)return a;
        st[v]=-1;return Search(st);
    }
    static void Main(string[] args) {
        using(var input=new StreamReader(args[0])) {
            string line;
            while((line=input.ReadLine())!=null) {
                string[] field=line.Split(' ');
                string id=field[0];dim=int.Parse(field[1]);goal=int.Parse(field[2])+1;limit=int.Parse(field[3]);
                int mask=int.Parse(field[4]), bits=int.Parse(field[5]);
                int[] p=Array.ConvertAll(field[6].Split(','),int.Parse);
                n=1<<dim;var st=new sbyte[n];colours=new int[n];degree=new int[n];available=new int[n];
                component=new int[n];queue=new int[n];change=new sbyte[n];
                for(int v=0;v<n;v++){st[v]=(sbyte)(((v&mask)==bits)?0:-1);if(v>0)colours[v]=colours[v>>1]^(v&1);}
                foreach(int v in p)if((v&mask)!=bits)st[v]=1;
                nodes=0;witness=null;tree=new List<short>();
                int result=Search(st);
                string data="-";
                if(result<0) {
                    var bytes=new byte[2*tree.Count];
                    Buffer.BlockCopy(tree.ToArray(),0,bytes,0,bytes.Length);
                    data=Convert.ToBase64String(bytes);
                } else if(result>0) data=string.Join(",",witness);
                Console.WriteLine(id+" "+result+" "+nodes+" "+data);
                Console.Out.Flush();
                if(result>0 && dim==9 && goal>=193)return;
            }
        }
    }
}
