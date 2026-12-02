    static long maximum;
    static bool capped;
    static void Main(string[] args) {
        for(int i=1;i<512;i++)pop[i]=pop[i>>1]+(i&1);
        for(int i=0;i<9;i++)axis[1<<i]=i;
        maximum=long.Parse(args[1]);target=192;step=1;deleted=new int[0];
        foreach(string row in File.ReadLines(args[0])) {
            string[] fields=row.Split(' ');
            baseSet=Array.ConvertAll(fields[1].Split(','),int.Parse);
            foreach(int v in baseSet)Toggle(v,true);
            outside=Enumerable.Range(0,512).Where(x=>!on[x] && (pop[x]&1)==(pop[baseSet[0]]&1)).ToArray();
            states=emitted=trial=0;capped=false;
            Console.WriteLine("P "+fields[0]);
            Examine();
            Console.WriteLine("F "+states+" "+emitted+" "+(capped?1:0));
            foreach(int v in baseSet)Toggle(v,false);
        }
    }
}
