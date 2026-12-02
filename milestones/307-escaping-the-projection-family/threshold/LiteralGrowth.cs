using System;
using System.IO;
using System.Linq;
partial class Colour {
    public static void LiteralMain(string[] args){
        n=9;size=512;target=192;coreEdges=int.Parse(args[2]);loCore=target-coreEdges;hiCore=loCore+coreEdges;
        var parents=File.ReadAllLines(args[0]);archive=new System.Collections.Generic.HashSet<string>(File.ReadAllLines(args[1]));
        long charts=0,distinct=0;
        using(output=new StreamWriter(args[3])){
            for(source=0;source<parents.Length && !stop;source++){
                int[] donor=Array.ConvertAll(parents[source].Split(','),int.Parse);
                for(originalOffset=0;originalOffset+coreEdges<donor.Length && !stop;originalOffset++){
                    charts++;int[] q=donor.Skip(originalOffset).Take(coreEdges+1).ToArray();
                    if(coreShapes.Count>=35000)coreShapes.Clear();
                    if(!coreShapes.Add(Shape(q,coreEdges,false)))continue;
                    distinct++;Array.Copy(q,0,path,loCore,q.Length);foreach(int z in q)Put(z,true);
                    Left(loCore,hiCore);foreach(int z in q)Put(z,false);
                }
            }
            output.WriteLine("TOTAL "+charts+" "+distinct+" "+tailNodes+" "+String.Join(",",knownLengths)+" "+String.Join(",",newLengths));
        }
    }
}
class LiteralEntry {static void Main(string[] args){Colour.LiteralMain(args);}}
