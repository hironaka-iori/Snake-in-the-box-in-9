using System;
using System.IO;
using System.Linq;

partial class Support {
    public static void Exchange(string[] args){
        for(int m=1;m<512;m++){
            var bits=Enumerable.Range(0,9).Where(j=>(m&(1<<j))!=0).ToArray();
            count[m]=bits.Length;a1[m]=bits[0];if(bits.Length>1)a2[m]=bits[1];
        }
        int threshold=int.Parse(args[1]),oldMax=int.Parse(args[2]),newMax=int.Parse(args[3]);
        foreach(string line in File.ReadLines(args[0])){
            var parts=line.Split(' ');int id=int.Parse(parts[0]);
            int[] S=Array.ConvertAll(parts[1].Split(','),int.Parse);
            int[] drops=Array.ConvertAll(parts[2].Split(','),int.Parse);
            foreach(int v in S)Toggle(v,true);
            int parity=count[S[0]]%2;
            int[] outside=Enumerable.Range(0,512).Where(v=>count[v]%2==parity&&!on[v]).ToArray();
            int n=0,pass=0,need=threshold-2*(S.Length-1);
            foreach(int v in drops.Take(oldMax>0?oldMax:drops.Length)){
                if(!on[v])throw new InvalidDataException("Released site absent");
                Toggle(v,false);
                int[] pool=newMax>0&&newMax<outside.Length?outside.OrderByDescending(Score).ThenBy(w=>w).Take(newMax).ToArray():outside;
                n+=pool.Length;
                if(portCount>0)foreach(int w in pool){
                    Toggle(w,true);
                    if(zero==0&&leaves<=2&&(!(need==2)||(badLeaves==0&&portCount>=2))
                            &&(!(need==1)||(portCount>0&&(leaves<2||badLeaves<2)))){
                        Console.WriteLine("C "+id+" "+v+" "+w);pass++;
                    }
                    Toggle(w,false);
                }
                Toggle(v,true);
            }
            Console.WriteLine("F "+id+" "+n+" "+pass);
            foreach(int v in S)Toggle(v,false);
        }
    }
}
class ExchangeDriver {
    static void Main(string[] args){Support.Exchange(args);}
}
