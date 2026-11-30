using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

partial class Lift {
    void WindowsThrough(int centre) {
        for(int l=0;l<centre;l++) {
            int[] degree=new int[q.Length];int free=0;
            for(int r=l;r<q.Length;r++) {
                free++;
                foreach(int i in chords[r]) if(i>=l) {
                    if(degree[i]++==0)free--;
                    if(degree[r]++==0)free--;
                }
                if(r<=centre)continue;
                windows++;
                if(r-l+free>best)Exact(l,r,degree);
            }
        }
    }
    public static void RunCorners(string input,string result) {
        using(var w=new StreamWriter(result))
        foreach(string line in File.ReadLines(input)) {
            string[] fields=line.Split('\t');
            string tag=fields[0];int axis=int.Parse(fields[1]),dim=int.Parse(fields[2]);
            int[] path=Array.ConvertAll(fields[3].Split(','),int.Parse);
            int floor=int.Parse(fields[4]);
            for(int i=1;i<path.Length-1;i++) {
                int alt=path[i-1]^path[i]^path[i+1];
                int other=Array.IndexOf(path,alt);
                int start=(other>=0 && other<i)?other+1:0;
                int end=other>i?other-1:path.Length-1;
                if(start>=i || end<=i)throw new Exception("Invalid square corner");
                int[] changed=path.Skip(start).Take(end-start+1).ToArray();
                changed[i-start]=alt;
                var run=new Lift(changed,axis,dim);
                run.best=floor;run.witness=null;run.WindowsThrough(i-start);
                w.WriteLine(string.Join("\t",new object[]{tag,axis,i,start,end,run.windows,run.best,
                    run.witness==null?"":string.Join(",",run.witness)}));
            }
        }
    }
}
class Corners {
    static void Main(string[] args) {Lift.RunCorners(args[0],args[1]);}
}
