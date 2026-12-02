"""Produce induced terminal arms after changing one internal transition."""
import argparse
import json
from arms import HERE, four

def main(length,min_flank):
    donors,*_=four.banks('records')
    forbidden=[(1<<v)|sum(1<<(v^(1<<a)) for a in range(9)) for v in range(512)]
    old={four.key(q[j:j+length+1]) for q in donors for j in range(len(q)-length)}
    new={}
    for i,q in enumerate(donors):
        for offset in {0,len(q)-1-length}:
            arm=q[offset:offset+length+1]
            for a in range(9):
                for b in range(a):
                    h=(1<<a)^(1<<b)
                    suffix=sum(1<<(v^h) for v in arm)
                    blocked=0
                    for k in range(1,len(arm)):
                        before,after=arm[k-1:k+1];suffix ^= 1<<(before^h)
                        old_step=(before^after).bit_length()-1
                        if (min_flank<k<=length-min_flank and old_step in (a,b) and not blocked&suffix
                                and forbidden[before]&suffix==1<<(after^h)):
                            path=arm[:k]+[v^h for v in arm[k:]]
                            key=four.key(path)
                            if key not in old and key not in new:
                                four.verify(path,9)
                                new[key]=dict(label=f'{i}:{offset}:{k}:{h}',source=i,source_arm_start=offset,
                                    changed_step=k,new_transition=old_step^a^b,vertices=path)
                        blocked |= forbidden[before]
    ordered=sorted(new.values(),key=lambda row:abs(2*row['changed_step']-length))
    result=dict(core=length,min_flank=min_flank,prior_literal_shapes=len(old),entries=ordered)
    (HERE/f'mutated-{length}-flank{min_flank}.json').write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='ascii')
    print(length,min_flank,len(old),len(ordered))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('core',type=int);p.add_argument('min_flank',type=int)
    a=p.parse_args();main(a.core,a.min_flank)
