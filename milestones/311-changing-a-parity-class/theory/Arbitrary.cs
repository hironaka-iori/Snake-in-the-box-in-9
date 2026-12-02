using System;
using System.Collections.Generic;
using System.IO;

partial class Facet122
{
    struct ExceptionalLayer { public Bits S, TightSites; }
    static int[] members=new int[256];
    static Bits[] present=new Bits[2], seen=new Bits[2];
    static int[] branch=new int[256];
    static long candidates, ordinary, single, doubleAdd;
    static StreamWriter certificates;
    static int pairRow,caseType,cyclesSeen,sampleLimit;

    static List<int> Points(Bits v) {
        var list=new List<int>();
        while(v.Any) { int p=v.First;v^=bit[p];list.Add(p); }
        return list;
    }
    static bool IsExceptionalForest(Bits s,int y) {
        Bits near=s&adjacent[y];
        if(near.Count>2) return false;
        foreach(int x in Points(near)) if((s&adjacent[x]).Count>2) return false;
        if(near.Count<2)return true;
        int start=near.First;Bits aim=near^bit[start];
        Bits front=bit[start],rest=s^bit[y]^bit[start];
        while(front.Any) {
            int v=front.First;front^=bit[v];Bits more=adjacent[v]&rest;
            if((more&aim).Any) return false;
            rest^=more;front|=more;
        }
        return true;
    }
    static List<ExceptionalLayer> Exceptions(Bits u) {
        var rows=new List<ExceptionalLayer>();
        foreach(int y in Points(~u)) {
            Bits n=u&adjacent[y];var neighbours=Points(n);
            for(int choice=0;choice<(1<<neighbours.Count);choice++) {
                int keep=Pop((ulong)choice),extra=4-neighbours.Count+keep;
                if(keep>2 || extra<0)continue;
                if(extra>1)throw new Exception("Unexpected outsider neighbourhood");
                Bits s=(u^n)|bit[y];
                for(int i=0;i<neighbours.Count;i++)if((choice&(1<<i))!=0)s|=bit[neighbours[i]];
                if(extra==0) {
                    if(IsExceptionalForest(s,y))rows.Add(new ExceptionalLayer{S=s,TightSites=Tight(s)});
                } else foreach(int z in Points(u^n)) {
                    Bits w=s^bit[z];
                    if(IsExceptionalForest(w,y))rows.Add(new ExceptionalLayer{S=w,TightSites=Tight(w)});
                }
            }
        }
        return rows;
    }
    static int Inspect(Bits a,Bits b,out int shorts,out int components,out int maxPart) {
        // Zero means a linear forest. A positive result gives the
        // vertices of a forced cycle in branch[].
        present[0]=a;present[1]=b;seen[0]=a;seen[1]=b;
        shorts=components=maxPart=cyclesSeen=0;int smallest=257;
        while(seen[0].Any||seen[1].Any) {
            int side=seen[0].Any?0:1,v=seen[side].First;
            int h=0,t=1;members[0]=128*side+v;seen[side]^=bit[v];bool endpoint=false;
            while(h<t) {
                int p=members[h++],s=p>>7,w=p&127;
                if((adjacent[w]&present[s]).Count+(present[1-s].Has(w)?1:0)<2)endpoint=true;
                Bits more=adjacent[w]&seen[s];seen[s]^=more;
                while(more.Any){int x=more.First;more^=bit[x];members[t++]=128*s+x;}
                if(seen[1-s].Has(w)){seen[1-s]^=bit[w];members[t++]=128*(1-s)+w;}
            }
            if(!endpoint){cyclesSeen++;if(t<smallest){smallest=t;Array.Copy(members,branch,t);}}
            if(t<=2)shorts++;components++;maxPart=Math.Max(maxPart,t);
        }
        return smallest==257?0:smallest;
    }
    static void Record(Bits a,Bits b) {
        candidates++;
        if(caseType==0)ordinary++;else if(caseType==3)doubleAdd++;else single++;
        if(candidates<=sampleLimit)certificates.WriteLine("{0} {1} {2} {3} {4} {5}",pairRow,caseType,a.lo,a.hi,b.lo,b.hi);
    }
    static void Grow(Bits a,Bits b,int da,int db,Bits fixedA,Bits fixedB) {
        if(da<0||db<0)return;
        Bits tA=Tight(a)&b,tB=Tight(b)&a;
        if(tA.Count>3*da+db || tB.Count>3*db+da)return;
        int[] options;
        if((tA|tB).Any) {
            int side=!tA.Any || (tB.Any&&db<da)?1:0;
            int x=(side==0?tA:tB).First;
            var r=new List<int>();
            foreach(int y in Points(bit[x]|(adjacent[x]&(side==0?a:b))))r.Add(128*side+y);
            r.Add(128*(1-side)+x); options=r.ToArray();
        } else {
            int shorts,c,maxPart,cycle=Inspect(a,b,out shorts,out c,out maxPart);
            if(cyclesSeen>da+db)return;
            if(cycle==0) {
                if(shorts>2+da+db||c>41+da+db)return;
                if(da+db==0) {Record(a,b);return;}
                Fill(a,b,da,db,fixedA,fixedB,0);return;
            }
            options=new int[cycle];Array.Copy(branch,options,cycle);
        }
        foreach(int x in options) {
            int q=x&127;
            if(x<128) {
                if(da==0||fixedA.Has(q))continue;
                Grow(a^bit[q],b,da-1,db,fixedA,fixedB);fixedA|=bit[q];
            } else {
                if(db==0||fixedB.Has(q))continue;
                Grow(a,b^bit[q],da,db-1,fixedA,fixedB);fixedB|=bit[q];
            }
        }
    }
    static void Fill(Bits a,Bits b,int da,int db,Bits fixedA,Bits fixedB,int firstSite) {
        if(da+db==0) {
            int shorts,c,largest;
            if(Inspect(a,b,out shorts,out c,out largest)!=0)throw new Exception("Deletion created a cycle");
            if(c<=41&&shorts<=2)Record(a,b);
            return;
        }
        int side=da>0?0:1;
        Bits open=side==0?(a&~fixedA):(b&~fixedB);
        foreach(int v in Points(open)) {
            int p=128*side+v;if(p<firstSite)continue;
            if(side==0)Fill(a^bit[v],b,da-1,db,fixedA,fixedB,p+1);
            else Fill(a,b^bit[v],da,db-1,fixedA,fixedB,p+1);
        }
    }
    static bool Baseline(Bits a,Bits b,int da,int db) {
        Bits tA=Tight(a)&b,tB=Tight(b)&a;
        if(tA.Count>3*da+db||tB.Count>3*db+da)return false;
        if(!(tA|tB).Any) {
            int shorts,c,largest,cycle=Inspect(a,b,out shorts,out c,out largest);
            if(cyclesSeen>da+db)return false;
            if(cycle==0)return shorts<=6+da+db && c<=43+da+db;
            int[] options=new int[cycle];Array.Copy(branch,options,cycle);
            foreach(int x in options) {
                int v=x&127;
                if((x<128?da:db)==0)continue;
                if(x<128?Baseline(a^bit[v],b,da-1,db):Baseline(a,b^bit[v],da,db-1))return true;
            }
            return false;
        }
        int side=!tA.Any || (tB.Any&&db<da)?1:0;
        if(side==1)return BaselineClaw(b,a,db,da,tB);
        return BaselineClaw(a,b,da,db,tA);
    }
    static bool BaselineClaw(Bits a,Bits b,int da,int db,Bits bad) {
        int x=bad.First;
        if(db>0 && Baseline(a,b^bit[x],da,db-1))return true;
        if(da>0)foreach(int y in Points(bit[x]|(adjacent[x]&a)))
            if(Baseline(a^bit[y],b,da-1,db))return true;
        return false;
    }
    public static void ArbitraryMain(string[] args) {
        for(int x=1;x<65536;x++)first[x]=(x&1)!=0?0:1+first[x>>1];
        for(int v=0;v<128;v++)bit[v]=v<64?new Bits(1UL<<v,0):new Bits(0,1UL<<(v-64));
        for(int v=0;v<128;v++)for(int j=0;j<7;j++)adjacent[v]|=bit[v^(1<<j)];
        int firstRow=int.Parse(args[3]),endRow=int.Parse(args[4]),classLo=int.Parse(args[5]),classHi=int.Parse(args[6]);sampleLimit=int.Parse(args[7]);
        using(certificates=new StreamWriter(args[1]))using(var log=new StreamWriter(args[2])) {
            string[] inputs=File.ReadAllLines(args[0]);Bits old=new Bits();List<ExceptionalLayer> left=null;
            for(pairRow=firstRow;pairRow<Math.Min(endRow,inputs.Length);pairRow++) {
                string[] w=inputs[pairRow].Split(' ');Bits a=new Bits(ulong.Parse(w[0]),ulong.Parse(w[1]));
                Bits b=new Bits(ulong.Parse(w[2]),ulong.Parse(w[3]));bool saturated=w[4]=="1";
                candidates=ordinary=single=doubleAdd=0;
                if(!saturated&&!Baseline(a,b,4,4)){log.WriteLine("{0} 0 0 0 0",pairRow);continue;}
                if(left==null || (old^a).Any){left=Exceptions(a);old=a;}
                var right=Exceptions(b);
                if(!saturated&&classLo<=0&&classHi>=0){caseType=0;Grow(a,b,3,3,new Bits(),new Bits());}
                if(!saturated&&classLo<=1&&classHi>=1){
                    caseType=1;foreach(var e in left)if((e.TightSites&b).Count<=3)Grow(e.S,b,0,3,new Bits(),new Bits());
                }
                if(!saturated&&classLo<=2&&classHi>=2){
                    caseType=2;foreach(var e in right)if((e.TightSites&a).Count<=3)Grow(a,e.S,3,0,new Bits(),new Bits());
                }
                if(classLo<=3&&classHi>=3) {
                    caseType=3;
                    foreach(var e in left)foreach(var f in right) {
                        if((e.TightSites&f.S).Any||(f.TightSites&e.S).Any)continue;
                        int shorts,c,largest;
                        if(Inspect(e.S,f.S,out shorts,out c,out largest)==0&&c<=41&&shorts<=2)Record(e.S,f.S);
                    }
                }
                log.WriteLine("{0} 1 {1} {2} {3}",pairRow,ordinary,single,doubleAdd);log.Flush();certificates.Flush();
                if(candidates>0)Console.WriteLine("{0} {1} {2} {3}",pairRow,ordinary,single,doubleAdd);
            }
        }
    }
}
class ArbitraryRoot {public static void Main(string[] args){Facet122.ArbitraryMain(args);}}
