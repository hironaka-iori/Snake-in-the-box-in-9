"""Verify the local four-omission construction on every marked 189-edge donor."""
from repair import HERE,M,PREV
from scan import load,save
from witness import checked

def main():
    d=load(M/"310-recombining-missing-face-snakes/trade/mixed-16-1-0-16-r189-c150-cap3000-unmarked.json")
    F=set(load(PREV/"high-seeds.json")["face_vertices"])
    records=[]
    for j,row in enumerate(d["entries"]):
        original=row["vertices"]
        q=original if original[original.index(13)-1]==15 else original[::-1]
        i=q.index(13)
        a=q[i+2]^9
        b=q[i+10]^9
        assert {a,b}=={32,64}
        old=[13,13^a,9^a,8^a,a,4^a,4,4^b,12^b,8^b,9^b,1^b]
        new=[13,9,9^a,8^a,a,4^a,4,4^b,b,1^b]
        assert q[i:i+len(old)]==old
        candidate=q[:i]+new+q[i+len(old):]
        checked(candidate,9)
        removed=set(q)-set(candidate);added=set(candidate)-set(q)
        assert len(candidate)==188 and len(removed)==4 and len(added)==2
        assert {v for v in candidate if v<32}==F
        records.append(dict(parent=j,donor_reversed=q!=original,first_index=i,
            removed=sorted(removed),added=sorted(added),vertices=candidate))
    save(HERE/"four-omissions.json",dict(edges=187,donors=len(records),
        face_vertices=sorted(F),marked_path_by_donor=records))
    print(len(records),"checked constructions",flush=True)

if __name__=="__main__":main()
