"""Construct and verify endpoint paths which transfer between two ordered arms."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile
from lower import HERE, CSC, checked


def replay(a,b,source_root,da,target_root,db,axes):
    n=len(axes)
    def perm(v):
        return sum(1<<axis for bit,axis in enumerate(axes) if v>>bit&1)
    offset=a[source_root]^perm(b[target_root])
    b=[perm(v)^offset for v in b]
    arm_a=a[source_root::da]
    arm_b=b[target_root::db]
    assert arm_a[0]==arm_b[0]
    left=len(arm_a)-1
    sequence=list(reversed(arm_a))
    minimum=left
    checked(sequence,n)
    steps=[]
    for j,v in enumerate(arm_b[1:],1):
        first=next((i for i,x in enumerate(arm_a[1:left+1],1) if (x^v).bit_count()<=1),left+1)
        trims=left-first+1
        if trims:sequence=sequence[trims:]
        left=first-1
        minimum=min(minimum,len(sequence)-1)
        sequence.append(v)
        checked(sequence,n)
        steps.append(trims)
    if left:sequence=sequence[left:]
    assert sequence==arm_b
    minimum=min(minimum,len(sequence)-1)
    return dict(minimum=minimum,source_root=source_root,source_direction=da,
                target_root=target_root,target_direction=db,axes=axes,
                translation=offset,source_trims_per_target_step=steps)


def main(samples,start):
    rows=json.loads((HERE.parent/'248-rooted-arm-capacity/parents.json').read_bytes())['rows']
    donors={r['donor_index']:r['path'] for r in rows}
    a=donors[20]
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp)
        inp=work/'paths'
        ids=[30,49,59,69,73,99,114]
        lines=[' '.join(map(str,a))]+[' '.join(map(str,[i]+donors[i])) for i in ids]
        inp.write_text('\n'.join(lines))
        exe=work/'handover.exe'
        subprocess.run([CSC,'/nologo','/optimize+',f'/out:{exe}',HERE/'Handover.cs'],check=True)
        result=subprocess.check_output(list(map(str,[exe,inp,8,samples,start])),text=True)
    answers={}
    for line in result.splitlines():
        idx,floor,root_a,da,root_b,db,axes=line.split()
        key=int(idx)
        cert=replay(a,donors[key],int(root_a),int(da),int(root_b),int(db),list(map(int,axes.split(','))))
        assert cert['minimum']==int(floor)
        answers[idx]=cert
    file=HERE/f'eight-handover-{start}-{start+samples}.json'
    file.write_text(json.dumps(answers,separators=(',',':'))+'\n')
    print({k:v['minimum'] for k,v in answers.items()},flush=True)


if __name__=='__main__':
    main(*map(int,sys.argv[1:]))
