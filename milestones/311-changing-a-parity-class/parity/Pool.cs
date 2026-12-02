    // Called with the pool selected. A completion is allowed to remove sites
    // only from the pool. Mandatory sites are never put in the deletion list.
    static bool[] locked=new bool[512];
    static int[] pool;
    static List<int> removed=new List<int>();
    static long visits,limit;
    static bool capped,mark;

    static HashSet<int> Repairs(int v,int remaining) {
        var edits=new HashSet<int>();
        if(!locked[v])edits.Add(v);
        for(int j=0;j<9;j++) {
            int t=v^(1<<j),mask=masks[t];
            if(pop[mask]>remaining+2)continue;
            for(int k=0;k<9;k++)if((mask&(1<<k))!=0 && !locked[t^(1<<k)])edits.Add(t^(1<<k));
        }
        return edits;
    }
    static void Below() {
        if(visits>=limit){capped=true;return;}
        visits++;
        int remaining=size-(target+1)/2;
        if(remaining<0)return;
        HashSet<int> options=null;
        if(capZero>0) {
            foreach(int v in pool)if(on[v] && degree[v]+single[v]==0) {
                var r=Repairs(v,remaining);if(options==null || r.Count<options.Count)options=r;
            }
        } else if(capOne>2) {
            var leaves=new List<HashSet<int>>();
            foreach(int v in pool)if(on[v] && degree[v]+single[v]==1)leaves.Add(Repairs(v,remaining));
            leaves.Sort((x,y)=>x.Count.CompareTo(y.Count));
            options=leaves[0]; options.UnionWith(leaves[1]);options.UnionWith(leaves[2]);
        } else {
            int need=target-2*(size-1);
            if((mark || size<=(target+2)/2) && need<=2 && isolated==0 && leaves<=2 && ports>=need && !(need==2 && unusableEnds>0)) {
                emitted++;Console.WriteLine("S "+string.Join(",",removed));
            }
            options=new HashSet<int>(pool.Where(v=>on[v] && !locked[v]));
        }
        if(remaining==0)return;
        int[] order=options.OrderBy(v=>single[v]+degree[v]).ThenBy(v=>v).ToArray();
        foreach(int v in order) {
            if(capped)break;
            Toggle(v,false);removed.Add(v);Below();removed.RemoveAt(removed.Count-1);Toggle(v,true);
            locked[v]=true;
        }
        foreach(int v in order)locked[v]=false;
    }
    static void Main(string[] args) {
        for(int i=1;i<512;i++)pop[i]=pop[i>>1]+(i&1);
        for(int i=0;i<9;i++)axis[1<<i]=i;
        target=int.Parse(args[1]);limit=long.Parse(args[2]);mark=bool.Parse(args[3]);
        foreach(string line in File.ReadLines(args[0])) {
            string[] c=line.Split(' ');pool=Array.ConvertAll(c[1].Split(','),int.Parse);
            Array.Clear(locked,0,512);
            foreach(int v in pool){Toggle(v,true);if(mark && v<32)locked[v]=true;}
            visits=emitted=0;capped=false;Console.WriteLine("P "+c[0]);
            Below();Console.WriteLine("F "+visits+" "+emitted+" "+(capped?1:0));
            foreach(int v in pool)Toggle(v,false);
        }
    }
}
