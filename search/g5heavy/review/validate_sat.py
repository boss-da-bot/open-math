"""Independently validate a pathprop SAT witness (.pblk.sat adjacency lists): girth >= 5, fixed edges, min degrees of
labelled vertices, no induced path on LP vertices anywhere and none on LH vertices starting at h.
usage: python3 validate_sat.py spec.py witness.sat"""
import sys, itertools
sp = {}; exec(open(sys.argv[1]).read(), sp)
adj = {}
for line in open(sys.argv[2]):
    w = line.split()
    if w: adj[w[0]] = set(w[1:])
for a in adj:
    for b in adj[a]: assert a in adj.get(b, ()), ('asymmetric', a, b)
V = list(adj)
# girth
for a in V:
    for b, c in itertools.combinations(adj[a], 2):
        assert c not in adj[b], ('triangle', a, b, c)
        common = (adj[b] & adj[c]) - {a}
        assert not common, ('C4', a, b, c, common)
for u, v in sp['EDGES']: assert v in adj[u], ('fixed edge missing', u, v)
for v, d in sp['MINDEG'].items(): assert len(adj[v]) >= d, ('degree', v, len(adj[v]), d)
LP, LH = sp['LP'], sp['LH']
def longest(start, need, rooted):
    # DFS over induced paths from start; return a path with `need` vertices if one exists
    path = [start]; onp = {start}
    def rec():
        if len(path) == need: return True
        last = path[-1]
        for w in adj[last]:
            if w in onp: continue
            if any(w in adj[x] for x in path[:-1]): continue
            path.append(w); onp.add(w)
            if rec(): return True
            path.pop(); onp.discard(w)
        return False
    return list(path) if rec() else None
r = longest('h', LH, True) if LH <= len(V) else None
assert r is None, ('induced path from h', r)
if LP <= len(V):
    for s in V:
        r = longest(s, LP, False)
        assert r is None, ('induced path', r)
print('VALID witness:', len(V), 'vertices, girth >= 5, degrees ok, no induced P%d, no induced %d-path from h' % (LP, LH))
