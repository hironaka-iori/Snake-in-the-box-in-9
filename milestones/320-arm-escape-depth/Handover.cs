using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

class Handover {
    class Arm {
        public int root, step, length;
        public int[] last;
    }
    static List<Arm> Arms(int[] path, int n, bool contacts) {
        var arms = new List<Arm>();
        for (int root=0; root<path.Length; root++) foreach (int step in new int[]{-1,1}) {
            int length=step<0 ? root : path.Length-1-root;
            if(length==0) continue;
            var arm=new Arm{root=root,step=step,length=length};
            if(contacts) {
                arm.last=Enumerable.Repeat(length,1<<n).ToArray();
                for(int i=length;i>0;i--) {
                    int x=path[root+i*step];
                    arm.last[x]=i-1;
                    for(int b=0;b<n;b++) arm.last[x^(1<<b)]=i-1;
                }
            }
            arms.Add(arm);
        }
        return arms;
    }
    static int[] Permutation(int n,int rank) {
        var axes=Enumerable.Range(0,n).ToList();
        int[] order=new int[n];
        for(int i=n-1;i>=0;i--) {int j=rank%(i+1);rank/=i+1;order[i]=axes[j];axes.RemoveAt(j);}
        return order;
    }
    static void Main(string[] args) {
        var lines=File.ReadAllLines(args[0]);
        int n=int.Parse(args[1]), samples=int.Parse(args[2]),start=int.Parse(args[3]);
        int total=1;for(int i=2;i<=n;i++)total*=i;
        int[] a=Array.ConvertAll(lines[0].Split(' '),int.Parse);
        var first=Arms(a,n,true);int[] map=new int[1<<n];
        for(int row=1;row<lines.Length;row++) {
            string[] fields=lines[row].Split(' ');
            int id=int.Parse(fields[0]);int[] b=fields.Skip(1).Select(int.Parse).ToArray();
            var second=Arms(b,n,false);
            int best=0,br=-1,ar=-1,asign=0,bsign=0,perm=-1;
            int[] mapped=new int[b.Length];
            for(int sample=0;sample<samples;sample++) {
                int rank=(int)((long)(sample+start)*7919%total);
                int[] order=Permutation(n,rank);
                for(int axis=0;axis<n;axis++)for(int k=0;k<(1<<axis);k++)
                    map[(1<<axis)+k]=map[k]^(1<<order[axis]);
                for(int j=0;j<b.Length;j++)mapped[j]=map[b[j]];
                foreach(var x in first) {
                    if(x.length<=best)continue;
                    int rootVertex=a[x.root];
                    foreach(var y in second) {
                        int floor=Math.Min(x.length,y.length);
                        if(floor<=best)continue;
                        int shift=rootVertex^mapped[y.root],left=x.length,idx=y.root;
                        for(int j=1;j<=floor;j++) {
                            idx+=y.step;
                            left=Math.Min(left,x.last[mapped[idx]^shift]);
                            floor=Math.Min(floor,left+j-1);
                            if(floor<=best)break;
                        }
                        if(floor>best){best=floor;ar=x.root;asign=x.step;br=y.root;bsign=y.step;perm=rank;}
                    }
                }
            }
            Console.WriteLine(id+" "+best+" "+ar+" "+asign+" "+br+" "+bsign+" "+string.Join(",",Permutation(n,perm)));
        }
    }
}
