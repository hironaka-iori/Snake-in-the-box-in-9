        for(int i=0;i<origins.Length;i+=2) {
            ulong evenLo=0,evenHi=0,oddLo=0,oddHi=0;
            foreach(int x in origins[i]) {
                int v=permuted[x]&127;
                if(v<64)evenLo|=1UL<<v;else evenHi|=1UL<<(v-64);
            }
            foreach(int x in origins[i+1]) {
                int v=permuted[x]&127;
                if(v<64)oddLo|=1UL<<v;else oddHi|=1UL<<(v-64);
            }
            int parity=population[origins[i][0]]&1;
            for(int t=0;t<256;t++) {
                int r=256*parity+t,s=r^256;
                int a=Pop(evenLo&translated[r,0])+Pop(evenHi&translated[r,1]);
                int b=Pop(oddLo&translated[s,0])+Pop(oddHi&translated[s,1]);
                if(census[i/2,a,b]++==0){codes[i/2,a,b]=code;translations[i/2,a,b]=t;}
            }
        }
    }
    static long[,,] census=new long[11,50,49];
    static int[,,] codes=new int[11,50,49],translations=new int[11,50,49];
