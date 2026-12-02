using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;

// The first 165 literal transitions of both output paths already have a donor.
// Any longer congruent interval contains a 165-edge prefix, so indexing those
// short prefixes and extending every hit recovers the exact longest length.
class Literal {
    const int Min=165;
    class Probe {public int id,offset;public int[] word;}
    static string Key(int[] seq,int offset){
        int[] tau=new int[9];int next=1;char[] s=new char[Min];
        for(int j=0;j<Min;j++){
            int a=seq[offset+j];if(tau[a]==0)tau[a]=next++;s[j]=(char)(47+tau[a]);
        }
        return new string(s);
    }
    static int[] Word(string line){
        int[] q=Array.ConvertAll(line.Split(','),int.Parse),w=new int[q.Length-1];
        for(int i=0;i<w.Length;i++){int a=0;while((1<<a)!=(q[i]^q[i+1]))a++;w[i]=a;}return w;
    }
    static void Main(string[] args){
        var probes=File.ReadAllLines(args[0]).Select(Word).ToArray();
        var source=File.ReadAllLines(args[1]).Select(Word).ToArray();
        var lookup=new Dictionary<string,List<Probe>>();
        for(int u=0;u<probes.Length;u++)for(int j=0;j+Min<=probes[u].Length;j++){
            string s=Key(probes[u],j);List<Probe> hits;
            if(!lookup.TryGetValue(s,out hits))lookup[s]=hits=new List<Probe>();
            hits.Add(new Probe{id=u,offset=j,word=probes[u]});
        }
        int[] best=new int[probes.Length];string[] lines=new string[best.Length];
        for(int i=0;i<source.Length;i++)for(int rev=0;rev<2;rev++){
            var w=source[i];if(rev!=0)Array.Reverse(w);
            for(int j=0;j+Min<=w.Length;j++){
                List<Probe> hits;if(!lookup.TryGetValue(Key(w,j),out hits))continue;
                foreach(var p in hits){
                    int[] tau=new int[9],inv=new int[9];int k=0;
                    while(j+k<w.Length && p.offset+k<p.word.Length){
                        int a=w[j+k],b=p.word[p.offset+k];
                        if(tau[a]!=0 || inv[b]!=0){if(tau[a]!=b+1 || inv[b]!=a+1)break;}
                        else{tau[a]=b+1;inv[b]=a+1;}
                        k++;
                    }
                    if(k>best[p.id]){
                        best[p.id]=k;lines[p.id]=String.Join(" ",new int[]{p.id,k,i,rev,j,p.offset});
                    }
                }
            }
        }
        File.WriteAllLines(args[2],lines);
    }
}
