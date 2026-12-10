import json, glob, os, sys
R = os.path.dirname(os.path.abspath(__file__)) + "/../../.."
M40 = R + "/milestones/40-lower-bound-search"
sys.path.insert(0, M40 + "/src")
from canon import canon
def bank():
    return [e["vertex_sequence"] for e in json.load(open(R + "/work/bank9.json"))]
def coil():
    return json.load(open(M40 + "/logs/newmethod/bank_coils.json"))[0]
def read_lines(f):
    out = []
    for line in open(f):
        if ":" in line: line = line.split(":", 1)[1]
        try: s = [int(t) for t in line.split()]
        except ValueError: continue
        if len(s) > 100: out.append(s)
    return out
def others():
    fs = [M40 + "/data/fleet_seeds_189plus.txt", M40 + "/logs/newmethod/calib_classes.txt"] + glob.glob(M40 + "/logs/cal1/c*.txt")
    bc = {canon(s) for s in bank()}
    seen = set(); out = []
    for f in fs:
        for s in read_lines(f):
            c = canon(s)
            if c in bc or c in seen: continue
            seen.add(c); out.append(s)
    return out
