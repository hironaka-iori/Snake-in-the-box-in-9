"""Reconcile the per-donor four-omission enumerations and the local witnesses."""
from repair import HERE
from scan import load,save

def main():
    witnesses=load(HERE/"four-omissions.json")["marked_path_by_donor"]
    rows=[]
    for j in range(16):
        path=HERE/f"delete-4-donors{j}-{j+1}-cap1000000.json";d=load(path)
        assert d["donor_slice"]==[j,j+1] and d["capped"]==0
        assert d["processed"]==d["inequivalent_configurations"]
        high=[r for r in d["examples"] if r["edges"]==d["maximum"]]
        assert d["maximum"]>=187 and high
        rows.append(dict(donor=j,valid=d["valid_sets_by_donor"][0],configurations=d["processed"],
            states=d["states"],connected=sum(c for k,c in d["by_maximum"].items() if int(k)>=0),
            maximum=d["maximum"],example=[r["case"]["removed"] for r in high],
            agrees_with_local=any(set(w["vertices"])==set(witnesses[j]["vertices"]) for w in high)))
    result=dict(donors=len(rows),valid=sum(r["valid"] for r in rows),
        configurations=sum(r["configurations"] for r in rows),states=sum(r["states"] for r in rows),
        connected=sum(r["connected"] for r in rows),maximum=max(r["maximum"] for r in rows),
        rows=rows)
    save(HERE/"four-omission-census.json",result)
    print({k:v for k,v in result.items() if k!="rows"},flush=True)

if __name__=="__main__":main()
