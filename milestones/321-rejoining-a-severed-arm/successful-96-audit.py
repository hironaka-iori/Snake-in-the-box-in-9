"""Match prior intervals and attaining witnesses, and regenerate six independent exclusions."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent / "320-arm-escape-depth"))
from pivot import holes, normalise, shape

spec = spec_from_file_location("carlson_audit", HERE/"carlson-audit.py")
audit = module_from_spec(spec)
spec.loader.exec_module(audit)


def occurrences(path, segment):
    return [j for j in range(len(path)-len(segment)+1) if shape(path[j:j+len(segment)]) == shape(segment)]


def main():
    def read(path):
        return json.loads(path.read_bytes())
    donors = read(HERE.parent/"248-rooted-arm-capacity/parents.json")["rows"]
    cores = read(HERE.parent/"282-eight-dimensional-middle-in-the-full-cube/geometry.json")
    central = read(HERE.parent/"284-unrestricted-93-edge-middle/decisions.json")["central-91"]["core"]
    bank = read(HERE.parent.parent/"work/bank9.json")
    prior = read(HERE/"successful-96-at192.json")
    result = {}
    with TemporaryDirectory() as temp:
        for donor in donors:
            key, path = donor["donor_index"], donor["path"]
            if key not in (30,49,59,69,73):
                continue
            hh = [holes(normalise(path, side)[1:]) for side in (0,1)]
            assert hh == [[],[]]
            matches = {s:j for s,v in cores.items() if (j:=occurrences(path,v["middle"]))}
            shorter = occurrences(path,central)
            source = donor["origin"][1]
            attainer = bank[source]["vertex_sequence"]
            assert len(set(attainer)) == len(attainer) == 192
            assert all(((x^y).bit_count()==1)==(i+1==j) for j,y in enumerate(attainer) for i,x in enumerate(attainer[:j]))
            starts = occurrences(attainer,path)
            assert starts
            proofs = {}
            if key in (69,73):
                assert list(matches.values()) == [[1]] and shorter == [3]
            else:
                assert not matches and not shorter
                for colour in (0,1):
                    case = prior[f"{key}-p{colour}"]
                    assert case["status"] == "excluded" and case["cycles"] == []
                    cnf, pops = audit.encode(path,(),colour)
                    proofs[colour] = audit.validate_proof(case,cnf,Path(temp)/"arm.cnf") | {"opposite_colours":pops}
            result[key] = dict(nonroot_holes=hh, round282_occurrences=matches,round284_central91_starts=shorter,
                               attaining_bank_id=source,attaining_edge_starts=starts,verified_edges=191,interior_192_proofs=proofs)
    (HERE/"successful-96-audit.json").write_text(json.dumps(result,separators=(",",":"))+"\n")
    print("Five verified attainers, four interval occurrences and six formula/proof hash matches")


if __name__ == "__main__":
    main()
