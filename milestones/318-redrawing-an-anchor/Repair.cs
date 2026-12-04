using System;
using System.Collections.Generic;

partial class ParityLift {
    int changedIndex, previousValue;

    // List the fixed positions whose removal could make this failed gap feasible.
    HashSet<int> Blockers(int t,int phase) {
        var result=new HashSet<int>();
        var corners=new List<int>();
        if(t==0 || t==count-1) {
            int i=t==0?1:t-1;
            result.Add(i);
            for(int bit=1;bit<size;bit<<=1) corners.Add(walk[i]^bit);
        } else {
            result.Add(t-1);result.Add(t+1);
            int a=walk[t-1],diff=a^walk[t+1],one=diff & -diff,other=diff^one;
            if(one!=0 && other!=0 && (other&(other-1))==0) {
                corners.Add(a^one);corners.Add(a^other);
            }
        }
        int expected=t==0||t==count-1?1:2;
        foreach(int v in corners) {
            if(adjacent[v]!=expected+1) continue;
            for(int i=phase;i<count;i+=2) {
                int diff=v^walk[i];
                if(diff!=0 && (diff&(diff-1))==0 && Math.Abs(i-t)!=1) result.Add(i);
            }
        }
        return result;
    }

    bool Repair(int phase) {
        changedIndex=-1;
        if(repeated>1) return false;
        HashSet<int> options=null;
        if(repeated==1) {
            options=new HashSet<int>();
            for(int i=phase;i<count;i+=2) if(frequency[walk[i]]>1) options.Add(i);
            if(options.Count!=2) return false;
        }
        for(int t=1-phase;t<count;t+=2) {
            if(Choice(t)>=0) continue;
            var suspects=Blockers(t,phase);
            if(options==null) options=suspects;else options.IntersectWith(suspects);
            if(options.Count==0) return false;
        }
        if(options==null) return true;
        foreach(int i in options) {
            int old=walk[i], neighbour=walk[i>=2?i-2:i+2];
            Anchor(old,-1);
            for(int a=1;a<size;a<<=1)for(int b=a<<1;b<size;b<<=1) {
                int replacement=neighbour^a^b;
                if(frequency[replacement]!=0) continue;
                walk[i]=replacement;Anchor(replacement,1);
                if(Check(phase)) {changedIndex=i;previousValue=old;return true;}
                Anchor(replacement,-1);
            }
            walk[i]=old;Anchor(old,1);
        }
        return false;
    }
    void Restore() {
        if(changedIndex<0)return;
        Anchor(walk[changedIndex],-1);walk[changedIndex]=previousValue;Anchor(previousValue,1);
    }
}
