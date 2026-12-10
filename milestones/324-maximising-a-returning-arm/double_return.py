"""Regrow opposite-facet arms around two nonterminal returned components."""
import argparse
from itertools import combinations, groupby, permutations, product
from pathlib import Path
import json
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PREV = HERE.parent/'323-return-at-91'
sys.path.insert(0,str(PREV/'construct'))
from construct import CSC, DONORS, word
sys.path.insert(0,str(PREV/'audit'))
from longer_returns import neighbourhood, paths, verified, weave

def generate(label, holes):
    d, i, e = map(int,label.split('-'))
    core = DONORS[d][i:i+e+1]
    triples = paths(holes,2)
    seeds = {}
    for pair in combinations(triples,2):
        if neighbourhood(pair[0]) & set(pair[1]):
            continue
        for order in permutations(pair):
            for returns in product(*[(list(q),list(q[::-1])) for q in order]):
                for main in (core,core[::-1]):
                    found = weave(main,returns)
                    if not found:
                        continue
                    p = found['vertices']
                    seeds[tuple(p)] = p
                    extra = p[0]+256
                    if all((extra^v).bit_count()>1 for v in p[1:]) and extra not in p:
                        seeds[tuple([extra,*p])] = [extra,*p]
    return core, list(seeds.values())

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seconds',type=int,default=8)
    ap.add_argument('--width',type=int,default=230)
    ap.add_argument('--seed',type=int,default=324)
    ap.add_argument('--labels',nargs='*')
    args = ap.parse_args()
    cases = json.loads((PREV/'audit/return-existence.json').read_bytes())
    positives = json.loads((PREV/'audit/longer-returns.json').read_bytes())
    ledger = HERE/'two-return-constructions.json'
    out = json.loads(ledger.read_bytes()) if ledger.exists() else {}
    with TemporaryDirectory() as tmp:
        base = Path(tmp)
        exe = base/'grow.exe'
        subprocess.run([str(CSC),'/nologo','/optimize+','/out:'+str(exe),str(PREV/'construct/TwoEnds.cs')],
                       check=True,capture_output=True)
        for label in args.labels or [k for k,v in positives.items() if v.get('two_return_witness')]:
            core, seeds = generate(label,set(cases[label]['uncontacted']))
            assert seeds
            if label in out:
                seeds.insert(0,out[label]['vertices'])
            inp,dest = base/'seeds.txt',base/'out.txt'
            inp.write_text(''.join(','.join(map(str,p))+'\n' for p in seeds),encoding='ascii')
            subprocess.run([str(exe),str(inp),str(dest),str(args.width),str(args.seconds),str(args.seed)],
                           check=True,capture_output=True,timeout=args.seconds+12)
            summary,sequence = dest.read_text().splitlines()
            best = list(map(int,sequence.split(',')))
            checked = verified(best)
            runs = [list(xs) for _,xs in groupby(best,lambda v:v>>8)]
            native = [p for p in runs if p[0]<256]
            assert len(native)==3 and any(q in (core,core[::-1]) for q in native)
            others = [p for p in native if p not in (core,core[::-1])]
            assert all(q in runs[1:-1] and len(q)==3 for q in others)
            if checked['edges'] >= out.get(label,{}).get('edges',0):
                out[label] = dict(**checked,facet_runs=[len(p)-1 for p in runs],
                                  seed=args.seed,beam_width=args.width,seconds=args.seconds,
                                  starts=len(seeds),beam_counts=list(map(int,summary.split())))
                ledger.write_text(json.dumps(out,separators=(',',':'))+'\n',encoding='utf8')
            print(label,len(seeds),checked['edges'],flush=True)
            if checked['edges']>=192:
                break

if __name__ == '__main__':
    main()
