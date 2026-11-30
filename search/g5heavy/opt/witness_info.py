"""Summarise a pathprop SAT witness: real BFS layers vs the spec's LAYERS/LB/UB, degrees, active slots.
usage: python3 opt/witness_info.py spec.py witness.sat"""
import sys, collections
sp = {}; exec(open(sys.argv[1]).read(), sp)
adj = {}
for line in open(sys.argv[2]):
    w = line.split()
    if w: adj[w[0]] = set(w[1:])
act = [v for v in adj if adj[v]]
d = {'h': 0}; q = collections.deque(['h'])
while q:
    x = q.popleft()
    for y in adj[x]:
        if y not in d: d[y] = d[x] + 1; q.append(y)
print('active', len(act), 'edges', sum(len(adj[v]) for v in adj) // 2, 'real layers', sorted(collections.Counter(d.get(v, -1) for v in act).items()))
bad = [(v, L, d.get(v)) for v, L in sp.get('LAYERS', {}).items() if d.get(v) != L]
bad += [(v, 'LB', b, d.get(v)) for v, b in sp.get('LB', {}).items() if v in d and d[v] < b]
bad += [(v, 'UB', b, d.get(v)) for v, b in sp.get('UB', {}).items() if v in d and d[v] > b]
if 'UBALL' in sp: bad += [(v, 'UBALL', d.get(v)) for v in act if d.get(v, 99) > sp['UBALL']]
print('layer violations', bad[:20], len(bad))
print('labelled degrees', {v: len(adj.get(v, ())) for v in sp['LABELLED']})
print('degree histogram', sorted(collections.Counter(len(adj[v]) for v in act).items()))
