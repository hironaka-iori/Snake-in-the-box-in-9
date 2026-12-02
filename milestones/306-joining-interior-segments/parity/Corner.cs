using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

class Corner {
    int n, size, edges, words, target, donor, start, exterior;
    int[] q, alt, wt, left, right, placed;
    ulong[,] reach, conflict, require, forbid;
    bool[] legal;
    int[] stamp;
    int epoch;
    StreamWriter output;
    long visits, cap, successes, cores, capped;
    bool partial, found;

    bool Invalid(int x,int y,bool consecutive) {
        int d=wt[x^y];
        return consecutive ? d!=1 : d<=1;
    }
    static void Set(ulong[,] table,int row,int bit) {
        table[row,bit>>6]|=1UL<<(bit&63);
    }
    static bool Has(ulong[,] table,int row,int bit) {
        return (table[row,bit>>6]&(1UL<<(bit&63)))!=0;
    }
    void Union(ulong[,] into,int i,ulong[,] from,int j) {
        for(int w=0;w<words;w++)into[i,w]|=from[j,w];
    }
    bool Meet(ulong[,] a,int i,ulong[,] b,int j) {
        for(int w=0;w<words;w++)if((a[i,w]&b[j,w])!=0)return true;
        return false;
    }
    void Core(int[] original,int first,int last) {
        edges=last-first;words=(edges+64)/64;start=first;
        q=original.Skip(first).Take(edges+1).ToArray();
        alt=(int[])q.Clone();
        for(int i=1;i<edges;i++)alt[i]=q[i-1]^q[i]^q[i+1];
        reach=new ulong[edges+1,words]; conflict=new ulong[edges+1,words];
        for(int i=1;i<edges;i++)Set(reach,i,i);
        for(int i=0;i<edges;i++)for(int j=i+1;j<=edges;j++){
            bool consecutive=j==i+1;
            if(Invalid(q[i],q[j],consecutive))throw new Exception("Invalid original core");
            if(Invalid(alt[i],q[j],consecutive)){
                if(j==edges)Set(conflict,i,i);else Set(reach,i,j);
            }
            if(Invalid(q[i],alt[j],consecutive)){
                if(i==0)Set(conflict,j,j);else Set(reach,j,i);
            }
            if(Invalid(alt[i],alt[j],consecutive)){Set(conflict,i,j);Set(conflict,j,i);}
        }
        for(int k=1;k<edges;k++)for(int i=1;i<edges;i++)
            if(Has(reach,i,k))Union(reach,i,reach,k);
        epoch++;
    }
    // Each additional vertex forbids both equality and adjacency to every
    // internal core site. Distance to the two fixed tips is checked separately.
    bool Permits(int site) {
        if(stamp[site]==epoch)return legal[site];
        stamp[site]=epoch;
        for(int w=0;w<words;w++){require[site,w]=0;forbid[site,w]=0;}
        for(int i=1;i<edges;i++){
            if(wt[site^q[i]]<=1)Union(require,site,reach,i);
            if(wt[site^alt[i]]<=1)Set(forbid,site,i);
        }
        for(int i=1;i<edges;i++)if(Has(require,site,i))Union(forbid,site,conflict,i);
        return legal[site]=!Meet(require,site,forbid,site);
    }
    bool AssumptionsFit(int site,int count) {
        if(!Permits(site))return false;
        for(int i=0;i<count;i++){
            int v=placed[i];
            if(Meet(require,site,forbid,v)||Meet(require,v,forbid,site))return false;
        }
        return true;
    }
    void OutputPath(int l,int r) {
        var route=new List<int>();var flips=new List<int>();
        for(int j=l-1;j>=0;j--)route.Add(left[j]);
        for(int i=0;i<=edges;i++){
            bool changed=false;
            for(int j=0;j<l+r && !changed;j++)changed=Has(require,placed[j],i);
            if(changed)flips.Add(i);
            route.Add(changed?alt[i]:q[i]);
        }
        for(int j=0;j<r;j++)route.Add(right[j]);
        if(route.Count!=target+1)throw new Exception("Length");
        for(int i=0;i<route.Count;i++)for(int j=i+1;j<route.Count;j++)
            if(Invalid(route[i],route[j],j==i+1))throw new Exception("Invalid output path");
        output.WriteLine("PATH "+donor+" "+start+" "+edges+" "+l+" "+r+" "+
            (flips.Count==0?"-":String.Join(",",flips))+" "+String.Join(",",route));output.Flush();
        found=true;successes++;
    }
    bool CanAdd(int site,bool firstSide,int len,int count,int previous) {
        int dl=wt[site^q[0]],dr=wt[site^q[edges]];
        if((firstSide && len==0?dl!=1:dl<=1)||(!firstSide && len==0?dr!=1:dr<=1))return false;
        for(int i=0;i<count;i++){
            int d=wt[site^placed[i]];
            if(placed[i]==previous ? d!=1 : d<=1)return false;
        }
        return AssumptionsFit(site,count);
    }
    void Grow(bool firstSide,int l,int r) {
        if(found||partial)return;
        if(cap>0 && visits>=cap){partial=true;return;}
        visits++;
        if(l+r==exterior){OutputPath(l,r);return;}
        if(firstSide)Grow(false,l,r);
        int len=firstSide?l:r;
        int prev=len==0?(firstSide?q[0]:q[edges]):(firstSide?left[len-1]:right[len-1]);
        for(int a=0;a<n&&!found&&!partial;a++){
            int v=prev^(1<<a);
            if(!CanAdd(v,firstSide,len,l+r,prev))continue;
            placed[l+r]=v;
            if(firstSide){left[l]=v;Grow(true,l+1,r);}
            else{right[r]=v;Grow(false,l,r+1);}
        }
    }
    void Run(string[] args){
        var bank=File.ReadAllLines(args[0]).Select(s=>Array.ConvertAll(s.Split(','),Int32.Parse)).ToArray();
        n=Int32.Parse(args[1]);size=1<<n;target=Int32.Parse(args[2]);
        int trim=Int32.Parse(args[3]);cap=Int64.Parse(args[4]);
        int first=Int32.Parse(args[5]),stop=Int32.Parse(args[6]);
        wt=new int[size];for(int i=1;i<size;i++)wt[i]=1+wt[i&(i-1)];
        require=new ulong[size,4];forbid=new ulong[size,4];stamp=new int[size];legal=new bool[size];
        placed=new int[target+1];left=new int[target+1];right=new int[target+1];
        using(output=new StreamWriter(args[7])){
            for(donor=first;donor<stop;donor++){
                int[] orig=bank[donor];int length=orig.Length-1-trim;
                exterior=target-length;long total=0,hits=0,limits=0;
                for(int offset=0;offset<=trim;offset++){
                    Core(orig,offset,offset+length);visits=0;found=partial=false;
                    Grow(true,0,0);total+=visits;cores++;if(found)hits++;if(partial){limits++;capped++;}
                    if(n==9 && target>=192 && found)break;
                }
                output.WriteLine("ROW "+donor+" "+total+" "+limits+" "+hits);
                if(n==9 && target>=192 && hits!=0)break;
            }
            output.WriteLine("END "+cores+" "+capped+" "+successes);
        }
    }
    static void Main(string[] args){new Corner().Run(args);}
}
