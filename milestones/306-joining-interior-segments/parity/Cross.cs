using System;
using System.IO;
using System.Linq;

partial class Corner {
    int[] second;

    public void CrossRun(string[] args){
        int[][] seeds=File.ReadAllLines(args[0]).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();
        int[][] partners=File.ReadAllLines(args[1]).Select(s=>Array.ConvertAll(s.Split(','),int.Parse)).ToArray();
        n=9;size=512;target=int.Parse(args[2]);cap=int.Parse(args[3]);int first=int.Parse(args[4]),stop=int.Parse(args[5]);
        wt=new int[size];for(int i=1;i<size;i++)wt[i]=1+wt[i&(i-1)];
        require=new ulong[size,4];forbid=new ulong[size,4];stamp=new int[size];legal=new bool[size];
        placed=new int[target+1];left=new int[target+1];right=new int[target+1];
        long total=0,paired=0,duplicate=0,unchanged=0;
        using(output=new StreamWriter(args[6])){
            for(int a=0;a<seeds.Length;a++){
                var orig=seeds[a];
                for(int b=first;b<stop;b++){
                    second=partners[b];
                    if(orig.Length!=second.Length || orig[0]!=second[0] || orig[orig.Length-1]!=second[second.Length-1])continue;
                    if(orig.SequenceEqual(second)){duplicate++;continue;}
                    donor=a;partner=b;visitedThisPair=false;
                    Core(orig,0,orig.Length-1);visits=0;partial=found=false;exterior=target-edges;
                    Grow(true,0,0);total+=visits;paired++;if(partial)capped++;if(!visitedThisPair)unchanged++;
                    if(target>=192 && found)break;
                }
                if(target>=192 && found)break;
            }
            output.WriteLine("END "+paired+" "+capped+" "+successes+" "+total+" "+duplicate+" "+unchanged);
        }
    }
    int partner;bool visitedThisPair;
    void PositivePair(){output.WriteLine("PAIR "+donor+" "+partner);visitedThisPair=true;}
}
class CrossMain {static void Main(string[] args){new Corner().CrossRun(args);}}
