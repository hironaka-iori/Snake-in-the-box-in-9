#!/usr/bin/env python3
"""Product decomposition of bank snakes: light axes = 4 least-crossed. Prints idx, word (light axes
relabelled by first use), number of segments and segment sizes."""
import json, sys, collections, os
R = os.path.dirname(os.path.abspath(__file__)) + "/../../.."
B = [e["vertex_sequence"] for e in json.load(open(R + "/work/bank9.json"))]
def dec(s, k=4):
    t = [(s[i] ^ s[i+1]).bit_length() - 1 for i in range(len(s) - 1)]
    c = collections.Counter(t); light = sorted(range(9), key=lambda i: (c.get(i, 0), i))[:k]
    lab = {}; word = []; segs = [1]
    for x in t:
        if x in light: word.append(lab.setdefault(x, len(lab))); segs.append(1)
        else: segs[-1] += 1
    return ''.join(map(str, word)), segs, light
if __name__ == "__main__":
    for i, s in enumerate(B):
        w, segs, light = dec(s)
        print(i, w, len(segs), sum(segs), ' '.join(map(str, segs)))
