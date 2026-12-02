"""Construct the induced subdivision and check the occupied cube edges directly."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def walk_bits(start, change):
    while change:
        bit = change & -change
        start ^= bit
        change ^= bit
        yield start


def embed(n, edges):
    a = (n - 1).bit_length()
    b = max(1, (len(edges) - 1).bit_length())
    vertices = [sum(3 << (2*j) for j in range(a) if u >> j & 1) for u in range(n)]
    used = [set() for _ in vertices]
    routes = {}
    width = 2*a + 4*b
    for i, (u, v) in enumerate(edges):
        colour = 0
        while colour in used[u] or colour in used[v]:
            colour += 1
        used[u].add(colour)
        used[v].add(colour)
        flag = 1 << (width + colour)
        address = sum((12 if i >> j & 1 else 3) << (2*a+4*j) for j in range(b))
        p = [vertices[u], vertices[u] ^ flag]
        for delta in (address, vertices[u] ^ vertices[v], address, flag):
            p.extend(walk_bits(p[-1], delta))
        assert p[-1] == vertices[v] and len(p)-1 <= 2 + 4*b + 2*a
        routes[u,v] = p
    dimension = width + 1 + max(max(colours,default=-1) for colours in used)
    sites = set(vertices)
    claimed = set()
    for p in routes.values():
        interior = p[1:-1]
        assert len(interior) == len(set(interior)) and sites.isdisjoint(interior)
        sites.update(interior)
        claimed.update(tuple(sorted(edge)) for edge in zip(p, p[1:]))
    literal = {(v,v^(1<<j)) for v in sites for j in range(dimension)
               if not v & (1<<j) and v^(1<<j) in sites}
    assert claimed == literal
    return vertices, routes, dimension


def marker_trace(n, graph, pauses):
    neighbours = [[] for _ in range(n)]
    marker = 0
    for u,v in graph:
        neighbours[u].append(marker)
        neighbours[v].append(marker)
        marker += 1
    variables = []
    for incident in neighbours:
        variables.append([marker,*incident,marker+1])
        marker += 2
    blocks = []
    for i,path in enumerate(variables):
        if i:
            separator = [variables[i-1][-1],*range(marker,marker+pauses-2),path[0]]
            marker += pauses-2
            blocks.extend([[u,v] for u,v in zip(separator,separator[1:])])
        blocks.append(path)
    edges = sorted({tuple(sorted((u,v))) for path in blocks for u,v in zip(path,path[1:])})
    assert sum(len(path)-1 for path in blocks) == len(edges)
    assert max(Counter(x for edge in edges for x in edge).values()) <= 4
    anchors,routes,dimension = embed(marker,edges)
    visible=[];levels=[]
    for t,path in enumerate(blocks):
        q=[anchors[path[0]]]
        for u,v in zip(path,path[1:]):
            route = routes[tuple(sorted((u,v)))]
            if u>v:route=route[::-1]
            assert q[-1]==route[0]
            q.extend(route[1:])
        visible.extend(q);levels.extend([t]*len(q))
    # Independent geometry: every nonchronological close pair either imposes
    # one intended graph inequality, or is protected by a single hidden step.
    required = set()
    visits={}
    for j,(v,t) in enumerate(zip(visible,levels)):
        for bit in [-1,*range(dimension)]:
            other = v if bit < 0 else v^(1<<bit)
            for i in visits.get(other,()):
                if i==j-1:continue
                s=levels[i]
                if t==s+1 and bit>=0:continue
                assert s!=t and s%pauses==0 and t%pauses==0
                required.add((s//pauses,t//pauses))
        visits.setdefault(v,[]).append(j)
    assert required==set(graph)
    return dict(graph_vertices=n,graph_edges=len(graph),separator_steps=pauses,
                marker_vertices=marker,marker_edges=len(edges),visible_dimension=dimension,
                trace_positions=len(visible),independent_graph_constraints=len(required))


if __name__=="__main__":
    fixtures=[]
    for n in range(2,7):
        edges=list(combinations(range(n),2))
        fixtures.append(marker_trace(n,edges,4))
        fixtures.append(marker_trace(n,edges[::2],6))
        fixtures.append(marker_trace(n,[],2))
    independent=marker_trace(420,[(i,i+1) for i in range(419)],10)
    report=dict(finite_certificates=fixtures,long_path_graph=independent)
    (HERE/"examples.json").write_text(json.dumps(report,indent=2)+"\n",encoding="ascii")
    print(len(fixtures),independent)
