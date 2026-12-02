using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

partial class Lifts {
    static int n,qid,dim,bit,stride,lo,hi,crossings;
    static int[] q,index=new int[512];
    // Prefix sums of 1, k, k^2, h and h^2 over conflicting index pairs (k,h).
    static int[][] ps=new int[5][];
    static long intervals,coplanar,empty,stars,centres,valid,uncrossedValid;
    static StreamWriter wins;static bool stop,done,twice,occurrences;
    static int[][] related;
    static HashSet<string> unique=new HashSet<string>();
    static int Dist(int v){int d=0;while(v!=0){v&=v-1;d++;}return d;}
    static int[] Make(){
        int[] p=new int[n+2];Array.Copy(q,0,p,0,lo+1);
        for(int k=lo;k<=hi;k++)p[k+1]=q[k]^bit;
        Array.Copy(q,hi,p,hi+2,n-hi);return p;
    }
    static string Word(int[] p,bool rev){
        int[] axes=new int[dim];char[] word=new char[p.Length-1];int next=0;
        for(int t=0;t<word.Length;t++){
            int k=rev?p.Length-2-t:t,step=p[k]^p[k+1],a=0;
            while((1<<a)!=step)a++;if(axes[a]==0)axes[a]=++next;word[t]=(char)(47+axes[a]);
        }return new string(word);
    }
    static void Write(int[] p,int edited,int second=-1){
        valid++;if(crossings==0)uncrossedValid++;
        string f=Word(p,false),r=Word(p,true),k=String.CompareOrdinal(f,r)<=0?f:r;
        if(occurrences || unique.Add(k)){
            string edits=second<0?edited.ToString():edited+","+second;
            wins.WriteLine(qid+" "+bit+" "+lo+" "+hi+" "+edits+" "+crossings+" "+String.Join(",",p));wins.Flush();
        }
        if(stop&&p.Length-1>=192)done=true;
    }
    static void Repair(int[] p,int s){
        centres++;int original=p[s],fixedNext=s==0?p[1]:p[s-1];
        for(int b=0;b<dim;b++){
            int v=fixedNext^(1<<b);if(v==original)continue;
            if(s>0&&s+1<p.Length&&Dist(v^p[s+1])!=1)continue;
            bool good=true;
            for(int j=0;j<p.Length && good;j++)if(j!=s){
                int d=Dist(v^p[j]);good=Math.Abs(j-s)==1?d==1:d>1;
            }
            if(good){p[s]=v;Write(p,s);p[s]=original;if(done)return;}
        }
    }
    static int Weight(int which,int k,int h){
        if(which==0)return 1;if(which==1)return k;if(which==2)return k*k;
        if(which==3)return h;return h*h;
    }
    static void Tables(){
        for(int t=0;t<5;t++)Array.Clear(ps[t],0,ps[t].Length);
        for(int k=0;k<n;k++){
            int mirror=q[k]^bit;
            var near=twice?new List<int>():null;
            for(int a=-1;a<dim;a++){
                int u=a<0?mirror:mirror^(1<<a),h=index[u];if(h<0)continue;
                if(twice)near.Add(h);
                int at=(k+1)*stride+h+1;
                for(int t=0;t<5;t++)ps[t][at]=Weight(t,k,h);
            }
            if(twice)related[k]=near.ToArray();
        }
        for(int t=0;t<5;t++){int[] p=ps[t];
            for(int r=1;r<=n;r++){int s=0,here=r*stride,prev=here-stride;
                for(int h=1;h<=n;h++){s+=p[here+h];p[here+h]=s+p[prev+h];}}
        }
    }
    static int Sum(int t){
        int[] p=ps[t];int b=(hi+1)*stride,a=lo*stride;
        return p[b+lo+1]-p[a+lo+1]+p[b+n]-p[a+n]-p[b+hi]+p[a+hi]-Weight(t,lo,lo)-Weight(t,hi,hi);
    }
    static void Interval(){
        intervals++;if(crossings==0)coplanar++;
        int m=Sum(0);
        if(twice){if(m<=2*(dim+1))TwoRegular(m);return;}
        if(m>dim+1)return;
        int[] p;bool oneEdge=lo+1==hi;
        if(m==0){
            p=Make();
            if(oneEdge){stars++;Repair(p,lo);if(!done)Repair(p,hi+2);}
            else{empty++;Write(p,-1);for(int s=0;s<p.Length&&!done;s++)Repair(p,s);}
            return;
        }
        int sk=Sum(1),sh=Sum(3),k=-1,h=-1;
        if(!oneEdge&&(long)m*Sum(2)==(long)sk*sk)k=sk/m;
        if((long)m*Sum(4)==(long)sh*sh){int v=sh/m;if(!oneEdge||v==lo||v==hi)h=v;}
        if(k<0&&h<0)return;
        stars++;p=Make();if(k>=0)Repair(p,k+1);
        if(h>=0&&!done)Repair(p,h<=lo?h:h+2);
    }
    static void Collapsed(){
        // At an interior index, the two copies and their two wrong old neighbours
        // give three defects with no common vertex.
        intervals++;coplanar++;
        if(twice){TwoCollapsed();return;}
        if(lo>0&&lo+1<n)return;
        int mirror=q[lo]^bit;for(int k=0;k<n;k++)if(k!=lo&&Dist(mirror^q[k])<=1)return;
        int[] p=Make();int candidate=lo==0?0:p.Length-1;
        stars++;Repair(p,candidate);
    }
    static void Main(string[] args){
        dim=int.Parse(args[1]);stop=int.Parse(args[2])!=0;
        twice=args.Length>5&&args[5]=="2";occurrences=args.Length>6&&args[6]=="1";
        using(wins=new StreamWriter(args[3]))using(var outp=new StreamWriter(args[4])){
            foreach(string row in File.ReadLines(args[0])){
                q=Array.ConvertAll(row.Split(','),int.Parse);n=q.Length;stride=n+1;
                related=new int[n][];
                for(int t=0;t<5;t++)ps[t]=new int[stride*stride];
                for(int v=0;v<index.Length;v++)index[v]=-1;
                for(int i=0;i<n;i++)index[q[i]]=i;
                intervals=coplanar=empty=stars=centres=valid=uncrossedValid=0;
                for(int axis=0;axis<dim&&!done;axis++){
                    bit=1<<axis;Tables();
                    for(lo=0;lo<n&&!done;lo++){
                        hi=lo;crossings=0;Collapsed();
                        for(hi=lo+1;hi<n&&!done;hi++){
                            if((q[hi-1]^q[hi])==bit)crossings++;
                            Interval();
                        }
                    }
                }
                outp.WriteLine(String.Join(" ",new long[]{qid,intervals,coplanar,empty,stars,centres,valid,uncrossedValid}));outp.Flush();
                qid++;if(done)break;
            }
        }
    }
}
