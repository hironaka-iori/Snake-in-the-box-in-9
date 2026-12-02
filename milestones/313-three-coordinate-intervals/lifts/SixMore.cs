using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

// Translate an arbitrary interval by three bits. Each port uses an independently
// chosen shortest path. At most one chronological position can then change.
class SixMore {
    static int[] q,index=new int[512];static int[][] related;
    static int n,dim,mask,i,j,src;
    static int[] first=new int[6],second=new int[6];
    static int m,sk,sk2,sh,sh2,commonK,commonH;
    static int ca,cb;static bool stop,found,occ;
    static long scans,eligible,orders,pristine,repaired,stars;
    static StreamWriter wins;
    static int Dist(int v){int r=0;while(v!=0){r++;v&=v-1;}return r;}
    static void Adjust(int k,int h,int d){
        m+=d;sk+=d*k;sk2+=d*k*k;sh+=d*h;sh2+=d*h*h;
    }
    static void LeftEdge(int k,int h){
        if(commonK==-2){commonK=k;commonH=h;return;}
        if(commonK!=k)commonK=-1;if(commonH!=h)commonH=-1;
    }
    static void Defect(int x,int y){
        if(ca==-2){ca=x;cb=y;return;}
        if(ca!=x&&ca!=y)ca=-1;if(cb!=x&&cb!=y)cb=-1;
    }
    static int[] Make(int a,int b){
        int[] p=new int[n+6];Array.Copy(q,0,p,0,i+1);
        p[i+1]=q[i]^first[a];p[i+2]=q[i]^second[a];
        for(int k=i;k<=j;k++)p[k+3]=q[k]^mask;
        p[j+4]=q[j]^second[b];p[j+5]=q[j]^first[b];
        Array.Copy(q,j,p,j+6,n-j);return p;
    }
    static void Put(int[] p,int a,int b,int edit){
        if(edit<0)pristine++;else repaired++;
        if(occ||!found)wins.WriteLine(src+" "+mask+" "+i+" "+j+" "+a+" "+b+" "+edit+" "+String.Join(",",p));
        found=true;if(stop)wins.Flush();
    }
    static bool Repair(int[] p,int s,int a,int b){
        if(s<0)return false;int next=s==0?p[1]:p[s-1],old=p[s];
        for(int t=0;t<dim;t++){
            int v=next^(1<<t);if(v==old)continue;
            if(s>0&&s+1<p.Length&&Dist(v^p[s+1])!=1)continue;
            bool ok=true;
            for(int k=0;k<p.Length&&ok;k++)if(k!=s){
                int d=Dist(v^p[k]);ok=Math.Abs(k-s)==1?d==1:d>1;
            }
            if(ok){p[s]=v;Put(p,a,b,s);p[s]=old;return true;}
        }return false;
    }
    static void Check(int a,int b,int c1,int c2){
        orders++;int[] p=Make(a,b);ca=c1;cb=c2;
        if(j==i+1)Defect(i,j+6);
        for(int t=0;t<4&&(ca>=0||cb>=0||ca==-2);t++){
            int x=t<2?i+1+t:j+2+t;
            for(int k=0;k<p.Length&&(ca>=0||cb>=0||ca==-2);k++)
                if(Math.Abs(k-x)>1&&Dist(p[k]^p[x])<=1)Defect(x,k);
        }
        if(ca==-2){Put(p,a,b,-1);return;}
        if(ca<0&&cb<0)return;
        stars++;if(!Repair(p,ca,a,b))Repair(p,cb,a,b);
    }
    static void Interval(){
        scans++;
        if(m>dim+1)return;
        int c1=-2,c2=-2;
        if(m!=0){
            c1=(long)m*sk2==(long)sk*sk?sk/m+3:-1;
            c2=-1;if((long)m*sh2==(long)sh*sh){int h=sh/m;c2=h<=i?h:h+6;}
            if(c1<0&&c2<0)return;
        }
        eligible++;for(int a=0;a<6&&!(stop&&found);a++)for(int b=0;b<6&&!(stop&&found);b++)Check(a,b,c1,c2);
    }
    static void Process(){
        related=new int[n][];
        for(int k=0;k<n;k++){
            var arr=new List<int>();int mirror=q[k]^mask;
            for(int a=-1;a<dim;a++){
                int h=index[a<0?mirror:mirror^(1<<a)];if(h>=0)arr.Add(h);
            }related[k]=arr.ToArray();
        }
        for(i=0;i+1<n&&!(stop&&found);i++){
            m=sk=sk2=sh=sh2=0;commonK=commonH=-2;
            foreach(int h in related[i]){Adjust(i,h,1);if(h<=i)LeftEdge(i,h);}
            for(j=i+1;j<n&&!(stop&&found);j++){
                if(j>i+1)foreach(int k in related[j-1])if(k>=i&&k<j)Adjust(k,j-1,-1);
                foreach(int h in related[j])if(h<=i||h>=j){
                    Adjust(j,h,1);if(h<=i)LeftEdge(j,h);
                }
                // These left contacts survive every later right boundary.
                if(commonK==-1&&commonH==-1)break;
                Interval();
            }
        }
    }
    static void Main(string[] args){
        dim=int.Parse(args[1]);stop=args[2]=="1";occ=args[5]=="1";
        using(wins=new StreamWriter(args[3]))using(var sums=new StreamWriter(args[4])){
            foreach(string row in File.ReadLines(args[0])){
                q=Array.ConvertAll(row.Split(','),int.Parse);n=q.Length;
                for(int v=0;v<index.Length;v++)index[v]=-1;for(int k=0;k<n;k++)index[q[k]]=k;
                scans=eligible=orders=pristine=repaired=stars=0;found=false;
                for(int a=0;a<dim&&!(stop&&found);a++)for(int b=0;b<a&&!(stop&&found);b++)for(int c=0;c<b&&!(stop&&found);c++){
                    int[] bits={1<<c,1<<b,1<<a};mask=bits[0]^bits[1]^bits[2];int ix=0;
                    foreach(int x in bits)foreach(int y in bits)if(x!=y){first[ix]=x;second[ix++]=x^y;}
                    Process();
                }
                sums.WriteLine(String.Join(" ",new long[]{src,scans,eligible,orders,stars,pristine,repaired}));sums.Flush();
                src++;if(stop&&found)break;
            }
        }
    }
}
