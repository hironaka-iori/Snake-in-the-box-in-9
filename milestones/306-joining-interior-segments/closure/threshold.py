"""Compute the longest shared projected interval for each explicitly constructed exit."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import runpy
driver=runpy.run_path(str(Path(__file__).with_name("closure.py")))
HERE,ROUND,starting,read,save,CSC=(driver[k] for k in ("HERE","ROUND","starting","read","save","CSC"))

def masked(q,mask):
    result=[];labels={}
    for a,b in zip(q,q[1:]):
        step=a^b
        result.append(-1 if step&mask else labels.setdefault(step,len(labels)))
    return result

def main(other):
    sources,_=starting();record=read(HERE/"closure.json")
    previous=None
    for row in record["new189"]:
        if row["block"]!=previous:
            block=read(HERE/"blocks"/row["block"]);previous=row["block"]
        q=block["additions"][row["row"]]["vertices"]
        if "trim" in row:
            i=row["trim"];q=q[i:i+190]
        assert len(q)==190 and len(sources)==row["index"];sources.append(q)
    probes=[r["vertices"] for r in read(ROUND/"colour/outside-closure.json")["outside_all"]]
    assert len(probes)==7 and len(sources)==3752
    name="Visible" if other else "Shared"
    with TemporaryDirectory() as raw:
        p=Path(raw);e=p/"search.exe";a=p/"probes";b=p/"sources";out=p/"report"
        for f,rows in [(a,probes),(b,sources)]:
            f.write_text("\n".join(",".join(map(str,q)) for q in rows)+"\n",encoding="ascii")
        subprocess.run([CSC,"/nologo","/optimize+",f"/out:{e}",HERE/(name+".cs")],check=True)
        subprocess.run([e,a,b,out],check=True)
        lines=out.read_text().splitlines()
    if other:
        check=read(HERE/"escape-thresholds.json")
        records=[]
        for line in lines:
            data=line.split();i,length,source,rev,j,start,src_visible,query_visible,diags,survivors,windows=map(int,data[:11]);axis_map=list(map(int,data[11].split(",")))
            assert length==check["results"][i]["maximum"]
            q=sources[source][::-1] if rev else sources[source]
            assert masked(q[j:j+length+1],511^src_visible)==masked(probes[i][start:start+length+1],511^query_visible)
            records.append(dict(probe=i,maximum=length,closure_index=source,reversed=rev,oriented_closure_offset=j,probe_offset=start,source_visible=src_visible,probe_visible=query_visible,mapping=axis_map,diagonals=diags,surviving_centres=survivors,windows=windows))
        assert [r["probe"] for r in records]==list(range(7))
        save(HERE/"independent-thresholds.json",dict(source_sha256=sha256((HERE/"Visible.cs").read_bytes()).hexdigest(),results=records))
        print([r["maximum"] for r in records]);return
    results=[]
    for line in lines:
        i,length,query_mask,start,source,source_mask,j,rev=map(int,line.split())
        q=sources[source][::-1] if rev else sources[source]
        assert 155<=length<168 and query_mask.bit_count()==source_mask.bit_count()==3
        assert masked(probes[i][start:start+length+1],query_mask)==masked(q[j:j+length+1],source_mask)
        results.append(dict(probe=i,maximum=length,probe_mask=query_mask,probe_offset=start,
                            closure_index=source,closure_mask=source_mask,oriented_closure_offset=j,reversed=bool(rev)))
    assert [r["probe"] for r in results]==list(range(7))
    save(HERE/"escape-thresholds.json",dict(probes=7,donors=3752,source_sha256=sha256((HERE/"Shared.cs").read_bytes()).hexdigest(),results=results))
    print([r["maximum"] for r in results])
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--independent",action="store_true");main(p.parse_args().independent)
