using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

class Control {
    static string Name(int[] word){
        int[] labels=new int[9];int next=1;char[] seq=new char[word.Length];
        for(int i=0;i<word.Length;i++){
            int a=word[i];if(labels[a]==0)labels[a]=next++;
            seq[i]=(char)(47+labels[a]);
        }
        return new string(seq);
    }
    static int[][] Load(string f){
        return File.ReadAllLines(f).Select(line=>Array.ConvertAll(line.Split(','),int.Parse)).ToArray();
    }
    static void Add(int[] v,Dictionary<string,string[]> catalogue,string[] found,int mode,int k,int a,int b,int second=-1){
        string[] refs;
        if(!catalogue.TryGetValue(Name(v),out refs))return;
        for(int i=0;i<found.Length;i++)if(found[i]==null && refs[i]!=null)
            found[i]=mode+" "+refs[i]+" "+k+" "+a+" "+b+" "+second;
    }
    static string[] Classify(int[] w,Dictionary<string,string[]> catalogue,int dim,int donors,bool blocks){
        string[] found=new string[donors];Add(w,catalogue,found,0,0,0,0);
        int[] v=(int[])w.Clone();
        for(int k=0;k<v.Length;k++){
            int a=w[k];
            for(int b=0;b<dim;b++)if(a!=b){
                v[k]=b;
                Add(v,catalogue,found,1,k,a,b);
            }
            v[k]=a;
        }
        for(int a=0;a<dim;a++)for(int b=0;b<a;b++){
            Array.Copy(w,v,v.Length);
            for(int k=w.Length-1;k>0;k--){
                if(w[k]==a)v[k]=b;else if(w[k]==b)v[k]=a;else continue;
                Add(v,catalogue,found,2,k,a,b);
            }
        }
        if(blocks)for(int a=0;a<dim;a++)for(int b=0;b<a;b++){
            Array.Copy(w,v,v.Length);
            for(int j=0;j<w.Length;j++){
                if(w[j]!=a && w[j]!=b)continue;
                v[j]=w[j]==a?b:a;
                for(int k=j+1;k<w.Length;k++){
                    if(w[k]!=a && w[k]!=b)continue;
                    v[k]=w[k]==a?b:a;Add(v,catalogue,found,3,j,a,b,k);v[k]=w[k];
                }
                v[j]=w[j];
            }
        }
        return found;
    }
    static void Main(string[] args){
        int[] path=Load(args[0])[0];var donors=Load(args[1]);int dim=int.Parse(args[3]),tip=int.Parse(args[4]);
        bool blocks=args.Length>5 && args[5]=="blocks";
        using(var o=new StreamWriter(args[2])){
            for(int length=12;length<=path.Length-12;length++){
                var catalogue=new Dictionary<string,string[]>();
                for(int d=0;d<donors.Length;d++)for(int p=0;p+length<=donors[d].Length;p++){
                    int[] word=donors[d].Skip(p).Take(length).ToArray();
                    for(int i=0;i<2;i++){
                        string s=Name(word);
                        string[] refs;
                        if(!catalogue.TryGetValue(s,out refs))catalogue[s]=refs=new string[donors.Length];
                        if(refs[d]==null)refs[d]=d+" "+p+" "+i;
                        Array.Reverse(word);
                    }
                }
                for(int side=0;side<2;side++)for(int gap=0;gap<=tip;gap++){
                    int p=side==0?gap:path.Length-gap-length;
                    if(p<0 || p+length>path.Length)continue;
                    int[] word=path.Skip(p).Take(length).ToArray();
                    if(side==0)Array.Reverse(word);
                    foreach(string m in Classify(word,catalogue,dim,donors.Length,blocks))
                        if(m!=null)o.WriteLine(side+" "+gap+" "+length+" "+m);
                }
            }
        }
    }
}
