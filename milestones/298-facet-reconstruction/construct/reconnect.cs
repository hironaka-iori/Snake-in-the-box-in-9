using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// Remove multiple separated mutable intervals. Generate new connecting paths
// with the remaining vertices fixed, then reassemble the fixed components.
class Reconnect {
    static int d,n,axis,side,target,rounds,searchBudget,joinBudget,keep;
    static int[][] near;
    static int[] weight,master,walk,genPath,blocked,busy,degree;
    static bool[] fixedVertex;
    static List<int[]> components,saved=new List<int[]>();
    static Dictionary<string,List<int[]>> options;
    static List<int[]> chain;
    static Random rng;
    static int plans,generatorNodes,assemblyNodes,alternatives,visited,localNodes;
    static int[] best,rebuilt;
    static int changeScore;
    static int[] removeIndices;
    static string bestPlan="-",alternatePlan="-";
    static string bestBase="-",alternateBase="-";

    static bool Mutable(int v){return ((v>>axis)&1)==side;}
    static void Mark(int[] counts,int v,int sign){
        counts[v]+=sign;foreach(int w in near[v])counts[w]+=sign;
    }
    static void Verify(int[] p){
        if(new HashSet<int>(p).Count!=p.Length)throw new InvalidDataException("Repeated vertex");
        for(int j=0;j<p.Length;j++)for(int i=0;i<j;i++)
            if((weight[p[j]^p[i]]==1)!=(j==i+1))throw new InvalidDataException("Cube adjacency");
        var outer=new HashSet<int>(master.Where(v=>!Mutable(v)));
        if(!outer.SetEquals(p.Where(v=>!Mutable(v))))throw new InvalidDataException("Exterior");
    }
    static string Text(int[] p){return string.Join(",",Array.ConvertAll(p,v=>v.ToString()));}
    static string Plan(){return Text(removeIndices);}
    static string Key(int a,int b){return a.ToString()+"/"+b.ToString();}
    static int[] Reverse(int[] p){return p.Reverse().ToArray();}
    static bool Usable(int[] a){foreach(int v in a)if(busy[v]>0)return false;return true;}
    static void Use(int[] a,int val){foreach(int v in a)Mark(busy,v,val);}

    static void Record(int[] left,int[] right){
        int size=left.Length+right.Length;
        foreach(int[] part in chain)size+=part.Length;
        if(size<master.Length-3 || (rebuilt!=null && size<rebuilt.Length))return;
        var full=new List<int>(size);full.AddRange(left.Reverse());
        foreach(int[] part in chain)full.AddRange(part);
        full.AddRange(right);
        int[] p=full.ToArray();
        if(p.Length>best.Length){Verify(p);best=p;bestPlan=Plan();bestBase=walk==master?"-":Text(walk);}
        var changed=new HashSet<int>(p);changed.SymmetricExceptWith(master);
        if(changed.Count==0)return;
        int first=changed.First(),span=0;
        foreach(int v in changed)span|=v^first;
        int quality=1000*weight[span]+changed.Count;
        if(p.Length>=master.Length-1 && (saved.Count<10 || rng.Next(200)==0) &&
           !saved.Any(q=>q.SequenceEqual(p) || q.SequenceEqual(p.Reverse()))){
            Verify(p);if(saved.Count<10)saved.Add(p);else saved[rng.Next(1,saved.Count)]=p;
        }
        if(rebuilt==null || p.Length>rebuilt.Length || (p.Length==rebuilt.Length && quality>changeScore)){
            Verify(p);rebuilt=p;changeScore=quality;alternatePlan=Plan();
            alternateBase=walk==master?"-":Text(walk);alternatives++;
        }
    }

    static void Finish(int from,int to){
        foreach(var l in options[Key(from,-1)])if(Usable(l)){
            Use(l,1);
            int longest=-1,ties=0;
            foreach(var r in options[Key(to,-1)])if(Usable(r)){
                if(longest>=0 && r.Length<longest)break;
                longest=r.Length;Record(l,r);if(++ties==4)break;
            }
            Use(l,-1);
            if(best.Length>target)return;
        }
    }
    static void Join(int first,int tip,int taken){
        if(localNodes>=joinBudget || best.Length>target)return;
        localNodes++;assemblyNodes++;
        if(taken==(1<<components.Count)-1){Finish(first,tip);return;}
        for(int j=0;j<components.Count;j++)if((taken&(1<<j))==0){
            int[] c=components[j];
            for(int rev=0;rev<(c.Length==1?1:2);rev++){
                int other=rev==0?c[0]:c[c.Length-1];
                foreach(var a in options[Key(tip,other)])if(Usable(a)){
                    Use(a,1);chain.Add(a);chain.Add(rev==0?c:Reverse(c));
                    Join(first,rev==0?c[c.Length-1]:c[0],taken|1<<j);
                    chain.RemoveRange(chain.Count-2,2);Use(a,-1);
                    if(localNodes>=joinBudget || best.Length>target)return;
                }
            }
        }
    }
    static List<int[]> found;
    static HashSet<string> unique;
    static bool[] allowed;
    static int[] distance;
    static int end,cap,originalSize;
    static void Offer(int len){
        if(found.Count>=keep*4 && len<found[found.Count-1].Length-5)return;
        var copy=new int[len];Array.Copy(genPath,copy,len);
        if(!unique.Add(Text(copy)))return;
        found.Add(copy);
        if(found.Count>keep*5){
            found=found.OrderByDescending(p=>p.Length+rng.NextDouble()*4).Take(keep*2).ToList();
            unique=new HashSet<string>(found.Select(Text));
        }
    }
    static void Grow(int tip,int len){
        if(visited>=searchBudget)return;
        visited++;generatorNodes++;
        if(end>=0 && weight[tip^end]==1){
            if(blocked[end]==0)Offer(len);
            return;
        }
        if(end>=0 && (distance[tip]<0 || len+distance[tip]-1>cap))return;
        int offset=rng.Next(d),choices=0;
        Mark(blocked,tip,1);
        if(len<cap)for(int j=0;j<d;j++){
            int v=near[tip][(offset+j)%d];
            // tip is the sole previous prefix vertex adjacent to its next vertex.
            if(!allowed[v] || blocked[v]!=1)continue;
            choices++;genPath[len]=v;Grow(v,len+1);
            if(visited>=searchBudget)break;
        }
        Mark(blocked,tip,-1);
        if(end<0 && (choices==0 || len==originalSize || len==originalSize+1 || len==cap))Offer(len);
    }
    static List<int[]> Generate(int a,int b,int max,int orig){
        end=b;cap=max;originalSize=orig;
        allowed=new bool[n];
        for(int v=0;v<n;v++)if(Mutable(v) && !fixedVertex[v]){
            int k=degree[v]-(weight[v^a]==1?1:0)-(b>=0 && weight[v^b]==1?1:0);
            allowed[v]=k==0;
        }
        if(b>=0){
            distance=Enumerable.Repeat(-1,n).ToArray();
            int[] todo=new int[n];int size=1;todo[0]=b;distance[b]=0;
            for(int i=0;i<size;i++)foreach(int v in near[todo[i]])
                if(distance[v]<0 && (allowed[v] || v==a)){distance[v]=distance[todo[i]]+1;todo[size++]=v;}
            if(distance[a]<0 || distance[a]-1>cap)return new List<int[]>();
        }
        found=new List<int[]>();unique=new HashSet<string>();visited=0;
        if(b<0)Offer(0);
        Grow(a,0);
        var ordered=found.OrderByDescending(p=>p.Length+rng.NextDouble()*2).ToList();
        var chosen=ordered.Take(keep/2).ToList();
        chosen.AddRange(ordered.Skip(keep/2).OrderBy(p=>rng.Next()).Take(keep-chosen.Count));
        if(b<0 && !chosen.Any(p=>p.Length==0))chosen.Add(new int[0]);
        return chosen.OrderByDescending(p=>p.Length).ToList();
    }

    static void OnePlan(int[] indices){
        removeIndices=indices;plans++;
        var removed=new HashSet<int>(indices);
        fixedVertex=new bool[n];components=new List<int[]>();
        var fixedPart=new List<int>();
        for(int i=0;i<=walk.Length;i++){
            if(i==walk.Length || removed.Contains(i)){
                if(fixedPart.Count>0){components.Add(fixedPart.ToArray());fixedPart.Clear();}
            }else{fixedPart.Add(walk[i]);fixedVertex[walk[i]]=true;}
        }
        if(components.Count==0 || components.Count>6)return;
        degree=new int[n];
        for(int v=0;v<n;v++)foreach(int w in near[v])if(fixedVertex[w])degree[v]++;
        var ports=components.SelectMany(p=>new[]{p[0],p[p.Length-1]}).Distinct().ToList();
        var originals=new Dictionary<string,int[]>();
        for(int i=0;i<walk.Length;){
            if(!removed.Contains(i)){i++;continue;}
            int st=i;while(i<walk.Length && removed.Contains(i))i++;
            int[] path=walk.Skip(st).Take(i-st).ToArray();
            if(st==0)originals[Key(walk[i],-1)]=Reverse(path);
            else if(i==walk.Length)originals[Key(walk[st-1],-1)]=path;
            else{originals[Key(walk[st-1],walk[i])]=path;originals[Key(walk[i],walk[st-1])]=Reverse(path);}
        }
        options=new Dictionary<string,List<int[]>>();
        for(int i=0;i<ports.Count;i++){
            int a=ports[i];
            for(int j=i+1;j<=ports.Count;j++){
                int b=j==ports.Count?-1:ports[j];
                if(b>=0 && components.Any(c=>c.Contains(a)&&c.Contains(b)))continue;
                string key=Key(a,b);int[] original;
                bool retained=originals.TryGetValue(key,out original);
                int old=retained?original.Length:(b<0?5:weight[a^b]+3);
                var list=Generate(a,b,Math.Min(indices.Length+6,Math.Max(old+8,12)),old);
                if(retained && !list.Any(p=>p.SequenceEqual(original)))list.Add(original);
                list=list.OrderByDescending(p=>p.Length).ToList();options[key]=list;
                if(b>=0)options[Key(b,a)]=list.Select(Reverse).ToList();
            }
        }
        chain=new List<int[]>();localNodes=0;
        foreach(int start in Enumerable.Range(0,components.Count).OrderBy(i=>rng.Next())){
            var part=components[start];
            for(int rev=0;rev<(part.Length==1?1:2);rev++){
                var c=rev==0?part:Reverse(part);chain.Add(c);
                Join(c[0],c[c.Length-1],1<<start);chain.Clear();
                if(localNodes>=joinBudget || best.Length>target)return;
            }
        }
    }

    static int[][] Runs(int[] p){
        var r=new List<int[]>();int i=0;
        while(i<p.Length){if(!Mutable(p[i])){i++;continue;}
            int a=i;while(i<p.Length && Mutable(p[i]))i++;r.Add(Enumerable.Range(a,i-a).ToArray());}
        return r.ToArray();
    }
    static void Solve(){
        best=master;rebuilt=null;changeScore=-1;bestPlan="-";alternatePlan="-";
        bestBase="-";alternateBase="-";saved.Clear();saved.Add(master);
        plans=0;generatorNodes=0;assemblyNodes=0;alternatives=0;
        var seen=new HashSet<string>();
        for(int trial=0;trial<rounds && best.Length<=target;trial++){
            walk=trial%3==0?master:saved[rng.Next(saved.Count)];
            var runs=Runs(walk);if(runs.Length==0)break;
            var selected=new HashSet<int>();
            if(trial<runs.Length){foreach(int x in runs[trial])selected.Add(x);}
            else{
                int pieces=2+rng.Next(3);
                for(int c=0;c<pieces;c++){
                    var region=runs[rng.Next(runs.Length)];
                    int length=rng.Next(3)==0?region.Length:Math.Min(region.Length,2+rng.Next(17));
                    int at=rng.Next(region.Length-length+1);
                    foreach(int i in region.Skip(at).Take(length))selected.Add(i);
                }
            }
            int[] window=selected.OrderBy(v=>v).ToArray();
            if(window.Length>0 && seen.Add(saved.IndexOf(walk)+"|"+Text(window)))OnePlan(window);
        }
    }
    static void Main(string[] args){
        rounds=int.Parse(args[2]);searchBudget=int.Parse(args[3]);joinBudget=int.Parse(args[4]);keep=int.Parse(args[5]);
        int seed=int.Parse(args[6]);
        using(var file=new StreamWriter(args[1]))foreach(string l in File.ReadLines(args[0])){
            string[] fields=l.Split('|');int id=int.Parse(fields[0]);
            d=int.Parse(fields[1]);axis=int.Parse(fields[2]);side=int.Parse(fields[3]);target=int.Parse(fields[4]);
            master=Array.ConvertAll(fields[5].Split(','),int.Parse);n=1<<d;rng=new Random(seed+id*13+d);
            weight=new int[n];near=new int[n][];genPath=new int[n];blocked=new int[n];busy=new int[n];
            for(int v=0;v<n;v++){if(v>0)weight[v]=weight[v>>1]+(v&1);near[v]=new int[d];for(int j=0;j<d;j++)near[v][j]=v^(1<<j);}
            Solve();string row=id+"|"+plans+"|"+generatorNodes+"|"+assemblyNodes+"|"+alternatives+
                "|"+Text(best)+"|"+(rebuilt==null?"-":Text(rebuilt))+"|"+bestPlan+"|"+alternatePlan+
                "|"+bestBase+"|"+alternateBase;
            file.WriteLine(row);file.Flush();Console.WriteLine(row);
            if(d==9 && best.Length>target)break;
        }
    }
}
