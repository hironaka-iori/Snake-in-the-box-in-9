"""List missing 14-edge words with both truncations in the archive and locate them in 190-edge donors."""
from collections import Counter
import csv
import io
from zipfile import ZipFile
from enumerate import HERE,ROOT,bank,coordinates,normal,save,shape,verify,words


def main():
    donors,_=bank(9);short=words(donors,13);old=words(donors,14)
    absent={}
    for left,source in short.items():
        for new in range(min(9,2+max(map(int,left)))):
            w=left+str(new);right=normal(w[1:])
            if right not in short or w in old or shape(w)!=w:continue
            q=[0]
            for a in w:q.append(q[-1]^(1<<int(a)))
            if q[-1].bit_count()<=1:continue
            verify(q,9)
            absent[w]=dict(path=q,first_truncation=source,second_truncation=short[right],
                           endpoint_distance=q[-1].bit_count(),occurrences_in_190=0)
    with ZipFile(ROOT/"work/record_snakes.csv.zip") as z:
        rows=csv.DictReader(io.StringIO(z.read("snakes_dim9_190.csv").decode()))
        for i,row in enumerate(rows):
            q=list(map(int,row["vertices"].split()));verify(q,9)
            steps=coordinates(q)
            for j in range(len(steps)-13):
                pattern=shape(steps[j:j+14])
                if pattern in absent:
                    entry=absent[pattern];entry["occurrences_in_190"]+=1
                    entry.setdefault("first_190_source",[i,j,normal(steps[j:j+14])!=pattern])
    observed=sum(r["occurrences_in_190"]>0 for r in absent.values())
    save(HERE/"departures-14.json",dict(directed_short=len(short),directed_long=len(old),
            minimal_absent=len(absent),with_190_source=observed,by_distance=dict(Counter(r["endpoint_distance"] for r in absent.values())),words=absent))
    print("Missing",len(absent),"including",observed,"in 190-edge donors",flush=True)


if __name__=="__main__":main()
