using System;
using System.Collections.Generic;
using System.IO;

// Grow the two arms outwards from the inserted transition. A translated
// literal suffix is certified against the occupied prefix in one bit-set query.
class Words {
    static int dim, length, budget, cut, source, reversed, leftChanges;
    static int[] donor, step, block, left, right;
    static int[][] balls;
    static ulong[] closed;
    static ulong[][] rightClosed, ballMasks;
    static ulong[,,] suffix;
    static int[][][] lastMoves;
    static int size, chunks;
    static long leftArms, openings, branches, suffixQueries, totalCuts;
    static bool found;
    static StreamWriter output;

    static void Place(int x, bool adding) {
        foreach (int y in balls[x]) {
            ulong bit = 1UL << (y & 63);
            if (adding) {
                if (block[y]++ == 0) closed[y >> 6] |= bit;
            } else if (--block[y] == 0) closed[y >> 6] ^= bit;
        }
    }

    static void Record() {
        var path=new int[length+2];
        Array.Copy(left,path,cut+1);
        Array.Copy(right,cut,path,cut+1,length-cut+1);
        output.WriteLine("PATH "+source+" "+reversed+" "+cut+" "+leftChanges+" "+String.Join(",",path));
        output.Flush(); found=true;
    }

    // For a fixed pair of axes the translation of the suffix is fixed.
    // Only the last internally valid cut before the first obstruction is needed.
    static void FinishOne(int p,int remaining) {
        ulong[] forbidden=rightClosed[p];
        int translation=right[p]^donor[p], first=p+1;
        while(first<=length) {
            int x=donor[first]^translation;
            if ((forbidden[x>>6] & (1UL<<(x&63)))!=0) break;
            ++first;
        }
        if(first>length) {
            for(int j=p+1;j<=length;j++) right[j]=donor[j]^translation;
            Record(); return;
        }
        if(remaining==0) return;
        foreach(int move in lastMoves[p][first]) {
            int cutAt=move/size, moved=translation^(move%size), w=0;
            ++suffixQueries;
            while(w<chunks && (forbidden[w]&suffix[cutAt+1,moved,w])==0) ++w;
            if(w<chunks) continue;
            for(int j=p+1;j<=length;j++) right[j]=donor[j]^(j<=cutAt?translation:moved);
            Record(); return;
        }
    }

    static void GrowRight(int p,int remaining) {
        ++branches;
        int tip=right[p];
        if (p==length) { Record(); return; }
        if (remaining<=1) { FinishOne(p,remaining); return; }
        ulong[] before=rightClosed[p], after=rightClosed[p+1], ball=ballMasks[tip];
        for (int w=0;w<chunks;++w) after[w]=before[w]|ball[w];
        int expected=step[p];
        for (int a=-1; a<dim && !found; ++a) {
            int bit=a<0 ? expected : 1<<a;
            if (a>=0 && bit==expected) continue;
            int next=tip^bit;
            if ((before[next>>6] & (1UL<<(next&63)))!=0) continue;
            right[p+1]=next;
            GrowRight(p+1,remaining-(a<0?0:1));
        }
    }

    static void Open(int changed) {
        ++leftArms; leftChanges=changed;
        int start=left[cut];
        for (int a=0; a<dim && !found; ++a) {
            int tip=start^(1<<a);
            if (block[tip]!=1) continue;
            ++openings; right[cut]=tip;
            Array.Copy(closed,rightClosed[cut],chunks);
            GrowRight(cut,budget-changed);
        }
    }

    static void GrowLeft(int p,int changed) {
        if (p==0) { Open(changed); return; }
        int expected=step[p-1];
        for (int a=-1; a<dim && !found; ++a) {
            int bit=a<0 ? expected : 1<<a;
            if (a>=0 && (changed>=budget/2 || bit==expected)) continue;
            int next=left[p]^bit;
            if (block[next]!=1) continue;
            left[p-1]=next; Place(next,true);
            GrowLeft(p-1,changed+(a<0?0:1));
            Place(next,false);
        }
    }

    static void Prepare() {
        step=new int[length];
        for (int i=0;i<length;i++) step[i]=donor[i]^donor[i+1];
        for (int t=0;t<size;t++) for (int i=length;i>=0;i--) {
            for (int w=0;w<chunks;w++) suffix[i,t,w]=suffix[i+1,t,w];
            int v=donor[i]^t; suffix[i,t,v>>6]|=1UL<<(v&63);
        }
        var byJump=new List<int>[length,size];
        for(int s=0;s<length;s++) for(int a=0;a<dim;a++) {
            int jump=step[s]^(1<<a);
            if(jump==0) continue;
            for(int p=s;p>=0;p--) {
                int from=(p==s?s+2:s+1),w=0;
                ulong[] ball=ballMasks[donor[p]];
                while(w<chunks && (ball[w]&suffix[from,jump,w])==0) ++w;
                if(w<chunks) break;
                if(byJump[p,jump]==null) byJump[p,jump]=new List<int>();
                byJump[p,jump].Add(s);
            }
        }
        lastMoves=new int[length][][];
        for(int p=0;p<length;p++) {
            lastMoves[p]=new int[length+1][];
            var jumps=new List<int>();
            for(int jump=1;jump<size;jump++) if(byJump[p,jump]!=null) jumps.Add(jump);
            var options=new List<int>();
            for(int first=p+1;first<=length;first++){
                options.Clear();
                foreach(int jump in jumps){
                    var positions=byJump[p,jump];
                    int i=positions.BinarySearch(first-1);
                    if(i<0) i=~i-1;
                    if(i>=0) options.Add(positions[i]*size+jump);
                }
                lastMoves[p][first]=options.ToArray();
            }
        }
    }

    public static void Main(string[] args) {
        var inputs=File.ReadAllLines(args[0]);
        dim=int.Parse(args[1]); budget=int.Parse(args[2]);
        int first=int.Parse(args[3]),last=int.Parse(args[4]);
        int low=int.Parse(args[5]),high=int.Parse(args[6]);
        size=1<<dim; chunks=(size+63)/64;
        block=new int[size]; closed=new ulong[chunks]; balls=new int[size][]; ballMasks=new ulong[size][];
        for(int x=0;x<size;x++){
            balls[x]=new int[dim+1]; balls[x][0]=x;
            for(int a=0;a<dim;a++) balls[x][a+1]=x^(1<<a);
            ballMasks[x]=new ulong[chunks];
            foreach(int y in balls[x]) ballMasks[x][y>>6]|=1UL<<(y&63);
        }
        using(output=new StreamWriter(args[7])){
            for(source=first;source<last && !found;source++){
                donor=Array.ConvertAll(inputs[source].Split(','),int.Parse); length=donor.Length-1;
                left=new int[length+1]; right=new int[length+1]; suffix=new ulong[length+2,size,chunks];
                rightClosed=new ulong[length+2][];
                for(int p=0;p<rightClosed.Length;p++) rightClosed[p]=new ulong[chunks];
                leftArms=openings=branches=suffixQueries=totalCuts=0;
                for(reversed=0;reversed<2 && !found;reversed++){
                    if(reversed==1) Array.Reverse(donor);
                    Prepare();
                    for(cut=low;cut<=Math.Min(high,length) && !found;cut++){
                        left[cut]=donor[cut]; Place(left[cut],true); ++totalCuts;
                        GrowLeft(cut,0); Place(left[cut],false);
                    }
                }
                output.WriteLine("ROW "+String.Join(" ",new long[]{source,totalCuts,leftArms,openings,branches,suffixQueries}));
                output.Flush();
            }
        }
    }
}
