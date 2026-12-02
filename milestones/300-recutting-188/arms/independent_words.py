"""Independently replay the complete local transition-word language in the nine-cube."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CSC = Path("C:/Windows/Microsoft.NET/Framework64/v4.0.30319/csc.exe")


def code(path):
    axes = [x ^ y for x,y in zip(path,path[1:])]
    def order(word):
        lut={}
        return "".join(str(lut.setdefault(a,len(lut))) for a in word)
    return min(order(axes),order(reversed(axes)))


def main(k, limit):
    bank=ROOT/"work/bank9.json"
    source=HERE/"independent_words.cs"
    paths=[r["vertex_sequence"] for r in json.loads(bank.read_bytes())]
    archived={code(q) for q in paths}
    assert len(archived)==len(paths)==131 and all(len(q)==192 for q in paths)
    with TemporaryDirectory() as t:
        w=Path(t)
        inputs=w/"paths"; program=w/"words.exe"; output=w/"found"
        inputs.write_text("".join(",".join(map(str,q))+"\n" for q in paths),encoding="ascii")
        subprocess.run([str(CSC),"/nologo","/optimize+",f"/out:{program}",str(source)],check=True)
        subprocess.run([str(program),str(inputs),str(k),str(limit),str(output)],check=True)
        rows=output.read_text(encoding="utf8").splitlines()
    states=int(rows[0].split()[1])
    factors=int(rows[1].split()[1])
    levels=list(map(int,rows[2].split()[1].split(",")))
    assert len(levels)==limit+1
    actual={n:set() for n in range(191,limit+1)}
    for row in rows[3:]:
        n,word=row.split();n=int(n)
        q=[0]
        for a in word:q.append(q[-1]^(1<<int(a)))
        index={v:i for i,v in enumerate(q)}
        assert len(index)==len(q)==n+1 and code(q)==word
        assert all(abs(i-index.get(v^(1<<a),i))<=1 for i,v in enumerate(q) for a in range(9))
        actual[n].add(word)
    assert archived<=actual[191]
    new={n:sorted(words-archived) for n,words in actual.items()}
    record=dict(k=k,limit=limit,states=states,oriented_k_factors=factors,complete=True,
                source_sha256=sha256(source.read_bytes()).hexdigest(),archive_sha256=sha256(bank.read_bytes()).hexdigest(),
                visits=sum(levels[k:]),oriented_counts={j:levels[j] for j in range(k,limit+1)},
                archive_recovered=len(archived),unoriented_counts={n:len(words) for n,words in actual.items()},
                canonical_survivor_sha256={n:sha256(("\n".join(sorted(words))+"\n").encode()).hexdigest()
                                          for n,words in actual.items() if words},new_words=new)
    dest=HERE/f"independent-words-{k}-{limit}.json"
    pending=dest.with_suffix(".pending")
    pending.write_text(json.dumps(record,separators=(",",":"))+"\n",encoding="utf8")
    pending.replace(dest)
    print("k",k,"visited",record["visits"],"oriented 191/192",levels[191:],
          "unoriented",record["unoriented_counts"],"archived",len(archived),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("k",type=int)
    parser.add_argument("--limit",type=int,default=192)
    args=parser.parse_args()
    assert 2<=args.k<=190 and 191<=args.limit<=192
    main(args.k,args.limit)
