"""Enumerate minimum spans exceeding 192 for the same two-run geometry."""
from itertools import product
from pathlib import Path
import json

def parity(v):
    return v.bit_count() % 2

def main():
    source = json.loads(Path('wider.json').read_text())
    configurations = {}
    for row in source:
        prefix = row['label'].rsplit('-m',1)[0]
        item = (row['run'], row['ret'])
        assert configurations.setdefault(prefix, item) == item
    queue = []
    for prefix, (run, ret) in configurations.items():
        for enter, leave, bridge in product((0,1), (0,1), range(99)):
            # Traverse the entire retained run toward the bridge, then the
            # whole nonterminal return and the first vertical exit.
            target = len(run) + len(ret) + 1 + bridge
            if target <= 192:
                continue
            main_ends, tips = (run[0],run[-1]), (run[-1],run[0])
            final = (ret[0],ret[-1])[leave]
            tip = tips[enter]
            if parity(tip) ^ parity(final + 256) != target % 2:
                continue
            queue.append(dict(label=f'{prefix}-long-e{enter}-x{leave}-b{bridge}',
                              run=run,ret=ret,ports=[main_ends[enter],ret[0],ret[-1]],
                              nativeTips=[tip],p=parity(tip),target=target,
                              forcedOppEnd=final))
    assert len({x['label'] for x in queue}) == len(queue)
    Path('wider-longer.json').write_text(json.dumps(queue,separators=(',',':'))+'\n')
    print(len(configurations),len(queue))

if __name__ == '__main__':
    main()
