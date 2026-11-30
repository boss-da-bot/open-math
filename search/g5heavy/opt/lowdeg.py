"""List active witness vertices below the MC minimum degree, grouped by (root class, slot depth).
usage: python3 opt/lowdeg.py spec.py witness.sat DELTA"""
import sys, re, collections
sp = {}; exec(open(sys.argv[1]).read(), sp); D = int(sys.argv[3])
adj = {}
for line in open(sys.argv[2]):
    w = line.split()
    if w: adj[w[0]] = set(w[1:])
cnt = collections.Counter()
for v, nb in adj.items():
    if nb and len(nb) < D:
        r, *rest = v.split('.')
        cnt[(re.sub(r'\d+', '#', r), '.'.join('p' if c == 'p' else 'i' for c in rest))] += 1
for k, n in sorted(cnt.items()): print(k, n)
