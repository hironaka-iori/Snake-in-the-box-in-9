"""Consolidate every forward donor decision under its stated provenance."""
from six import HERE,save
from scan import load

def main():
    groups={}
    for bank in ("windows186","windows187","pool188","marked186","marked187"):
        results=[load(f) for f in HERE.glob(bank+"-*.json")]
        rows=[r for d in results for r in d["rows"]]
        assert all(d["exhausted"] for d in results)
        assert sorted(r["donor"] for r in rows)==list(range(results[0]["source_count"]))
        groups[bank]=dict(donors=len(rows),source_edges=results[0]["source_edges"],target=results[0]["target"],
            empty_base_count=sum(r["base_stars_or_empty"]==0 for r in rows),
            **{k:sum(r[k] for r in rows) for k in results[0]["totals"]})
    save(HERE/"coverage.json",groups)
    print(groups,flush=True)

if __name__=="__main__":main()
